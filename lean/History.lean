import Finite
namespace History
open Checks
variable {C Q : Type}
structure Row (C : Type) where
  payload : C
  tick : Nat
  size : Nat

structure Word (C : Type) where
  pre : Nat
  data : List (Row C)
  post : Nat

inductive Across (R : C → C → Prop) : List (Row C) → List (Row C) → Prop
  | nil : Across R [] []
  | add {x y : Row C} {xs ys : List (Row C)} :
    R y.payload x.payload → x.tick = y.tick+1 → x.size = y.size →
    Across R xs ys → Across R (x::xs) (y::ys)

theorem lengths {R : C → C → Prop} {xs ys : List (Row C)}
    (h : Across R xs ys) : xs.length = ys.length := by
  induction h <;> simp_all

inductive Edge (s : C) (R : C → C → Prop) : Word C → Word C → Prop
  | pack (a b : Nat) (u z : Row C) (xs ys : List (Row C)) :
    u.payload = s → u.tick = 0 → z.size = z.tick+3 → Across R xs ys →
    Edge s R ⟨a,u::xs,z.size+b⟩ ⟨a+u.size,ys++[z],b⟩

def weight (d i : Nat) (x : Row C) := if x.tick = i then x.size else d
def total (d : Nat) (i : Nat) : List (Row C) → Nat
  | [] => 0
  | x::xs => weight d i x + total d (i+1) xs

theorem identity {R : C → C → Prop} {xs ys : List (Row C)}
    (h : Across R xs ys) (z : Row C) (hz : z.size = z.tick+3) (d i : Nat)
    (hd : d = i+ys.length+3) :
    total d i (ys++[z]) = total d (i+1) xs + d := by
  induction h generalizing i with
  | nil =>
    simp [total,weight]
    simp at hd
    omega
  | @add x y xs ys hr ht hs h ih =>
    have v : weight d i y = weight d (i+1) x := by simp [weight,ht,hs]
    simp only [List.cons_append,total, v,ih (i+1) (by simp at hd; omega)]
    omega

def parity (w : Word C) : Nat :=
  let d := w.data.length + 2
  ((w.pre + total d 0 w.data) / d) % 2

theorem bipartite {s : C} {R : C → C → Prop} {x y : Word C}
    (e : Edge s R x y) : parity x ≠ parity y := by
  cases e with
  | pack a b u z xs ys hu ht hz h =>
    have hl := lengths h
    simp only [parity,List.length_cons,List.length_append,List.length_nil,hl]
    have hw : weight (ys.length+1+2) 0 u = u.size := by simp [weight,ht]
    rw [total,hw,identity h z hz _ 0 (by omega)]
    rw [← Nat.add_assoc a u.size, ← Nat.add_assoc (a+u.size), Nat.add_div_right _ (by omega)] 
    exact (show ∀ m : Nat, m % 2 ≠ (m+1)%2 by intro m; omega) _

-- A complete finite-state machine sees blanks and a deterministic transformation
-- for any whole row string. Allow even arbitrary transformations for each body.
def readState (d : Q → Q) (run : List (Row C) → Q → Q) (q : Q) (w : Word C) :=
  it d w.post (run w.data (it d w.pre q))

def Rich (s : C) (R : C → C → Prop) :=
  ∀ n : Nat, 0 < n → ∃ u z : Row C, ∃ xs ys : List (Row C),
    u.payload = s ∧ u.tick = 0 ∧ z.size = z.tick+3 ∧ Across R xs ys ∧
    u.size = n+3 ∧ z.size = n+3 ∧ u::xs = ys++[z]

theorem collision [DecidableEq Q] {s : C} {R : C → C → Prop} (h : Rich s R)
    (p : List Q) (hp : ∀ a, a ∈ p) (d : Q → Q) (run : List (Row C) → Q → Q) (q : Q) :
    ∃ x y, Edge s R x y ∧ readState d run q x = readState d run q y := by
  obtain ⟨a,b,hb,eq⟩ := uniform p hp d
  obtain ⟨u,z,xs,ys,h0,ht,hz,ha,hu,hz',he⟩ := h (b-a-3) (by omega)
  refine ⟨_,_, Edge.pack a a u z xs ys h0 ht hz ha,?_⟩
  simp only [readState,he,show z.size+a=b by omega,show a+u.size=b by omega]
  rw [eq q,eq]

def batch (f : Nat → C) (w i : Nat) : Nat → List (Row C)
  | 0 => []
  | n+1 => ⟨f i,i,w⟩ :: batch f w (i+1) n

theorem sameBody (f : Nat → C) (w i n : Nat) :
    (⟨f i,i,w⟩ : Row C)::batch f w (i+1) n =
    batch f w i n ++ [⟨f (i+n),i+n,w⟩] := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [batch, batch, List.cons_append]
    exact congrArg (List.cons _) (by
      simpa only [show i+1+n=i+(n+1) by omega] using ih (i+1))

theorem aligned {R : C → C → Prop} (f : Nat → C) (w i n : Nat)
    (h : ∀ k, k < i+n → R (f k) (f (k+1))) :
    Across R (batch f w (i+1) n) (batch f w i n) := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    exact .add (h i (by omega)) rfl rfl (ih (i+1) (fun k hk => h k (by omega)))

theorem rich_of_prefixes {s : C} {R : C → C → Prop}
    (h : ∀ n : Nat, ∃ f : Nat → C, f 0 = s ∧ ∀ k, k < n → R (f k) (f (k+1))) :
    Rich s R := by
  intro n _
  obtain ⟨f,hf,hh⟩ := h n
  exact ⟨⟨f 0,0,n+3⟩,⟨f n,n,n+3⟩,batch f (n+3) 1 n, batch f (n+3) 0 n,
    hf,rfl,rfl,aligned f (n+3) 0 n (by simpa using hh),rfl,rfl,
    by simpa using sameBody f (n+3) 0 n⟩

-- Only outgoing functionality is needed. Merging histories are allowed.
def TerminalAt (R : C → C → Prop) (c : C) : Nat → Prop
  | 0 => ¬ ∃ d, R c d
  | i+1 => ∃ d, R c d ∧ TerminalAt R d i

theorem back {R : C → C → Prop} (det : ∀ a b c, R a b → R a c → b = c)
    {x y : C} (h : R x y) (i : Nat) :
    TerminalAt R x (i+1) ↔ TerminalAt R y i := by
  constructor
  · rintro ⟨z,hz,hs⟩
    exact det x z y hz h ▸ hs
  · exact fun hy => ⟨y,h,hy⟩

open Classical in
noncomputable def score (R : C → C → Prop) : Nat → List (Row C) → Nat
  | _, [] => 0
  | 0, u::_ => if TerminalAt R u.payload 0 then 1 else 0
  | t+1, u::xs => if TerminalAt R u.payload (t+1) then 1 + score R t xs else 0

theorem score_aux {R : C → C → Prop} (det : ∀ a b c, R a b → R a c → b = c)
    {xs ys : List (Row C)} (h : Across R xs ys) (z : Row C) (t : Nat)
    (hl : t < ys.length) :
    score R t (ys++[z]) = (match t with | 0 => 0 | j+1 => score R j xs) := by
  induction h generalizing t with
  | nil => simp at hl
  | @add x y xs ys hr ht hs _ ih =>
    cases t with
    | zero =>
      have hn : ¬ TerminalAt R y.payload 0 := fun he => he ⟨_,hr⟩
      simp [score,hn]
    | succ t =>
      have eq := back det hr t
      have hz := ih t (by simpa using hl)
      simp only [List.cons_append,score,eq,hz]
      by_cases he : TerminalAt R x.payload t
      · have he2 := eq.mpr he
        cases t <;> simp_all only [score,if_pos]
      · have he2 := mt eq.mp he
        cases t <;> simp_all only [score,if_neg]

theorem score_step {s : C} {R : C → C → Prop}
    (det : ∀ a b c, R a b → R a c → b = c)
    {x y : Word C} (e : Edge s R x y) (t : Nat)
    (hs : TerminalAt R s t) (hl : t+1 < x.data.length) :
    score R t x.data = score R t y.data + 1 := by
  cases e with
  | pack a b u z xs ys hu ht hz h =>
    simp only [List.length_cons,lengths h] at hl
    have eq := score_aux det h z t (by omega)
    cases t <;> simp [score,hu,hs,eq,Nat.add_comm]

#print axioms bipartite
#print axioms collision
#print axioms rich_of_prefixes
#print axioms score_step
end History

namespace History
variable {C Q : Type}
-- Both exact terminal depth and the absence of longer paths follow by recursion.
def can (R : C → C → Prop) (x : C) : Nat → Prop
 | 0 => True
 | n+1 => ∃ y, R x y ∧ can R y n

theorem noMore {R : C → C → Prop} (det : ∀ a b c, R a b → R a c → b=c)
    {x : C} {n : Nat} (h : TerminalAt R x n) : can R x n ∧ ¬ can R x (n+1) := by
  induction n generalizing x with
  | zero =>
    exact ⟨trivial,fun ⟨y,hy,_⟩ => h ⟨y,hy⟩⟩
  | succ n ih =>
    obtain ⟨y,hy,h1⟩ := h
    obtain ⟨ok,fail⟩ := ih h1
    refine ⟨⟨y,hy,ok⟩,?_⟩
    rintro ⟨z,hz,h2⟩
    have := det x z y hz hy
    subst z; exact fail h2

theorem ofGap {R : C → C → Prop} {x : C} {n : Nat}
    (h : ¬can R x n) : ∃ t, TerminalAt R x t := by
  induction n generalizing x with
  | zero => exact False.elim (h trivial)
  | succ n ih =>
    by_cases he : ∃ y, R x y
    · obtain ⟨y,hy⟩ := he
      obtain ⟨t,ht⟩ := ih (x:=y) (fun hh => h ⟨y,hy,hh⟩)
      exact ⟨t+1,y,hy,ht⟩
    · exact ⟨0,he⟩

theorem toTrace {R : C → C → Prop} {x : C} {n : Nat} (h : can R x n) :
    ∃ f : Nat → C, f 0 = x ∧ ∀ i, i<n → R (f i) (f (i+1)) := by
  induction n generalizing x with
  | zero => exact ⟨fun _ => x,rfl,by simp⟩
  | succ n ih =>
    obtain ⟨y,hy,h1⟩ := h
    obtain ⟨f,hf,h2⟩ := ih h1
    refine ⟨fun i => match i with | 0 => x | j+1 => f j,rfl,?_⟩
    intro i hi
    cases i with
    | zero => change R x (f 0); rw [hf]; exact hy
    | succ i => exact h2 i (by omega)

noncomputable def two (R : C → C → Prop) (t : Nat) (x : Word C) :=
  if t+1 < x.data.length then score R t x.data % 2 else parity x

theorem proper_two {s : C} {R : C → C → Prop} (det : ∀ a b c, R a b → R a c → b = c)
    {x y : Word C} (e : Edge s R x y) (t : Nat) (hs : TerminalAt R s t) :
    two R t x ≠ two R t y := by
  have len : x.data.length = y.data.length := by
    cases e with
    | pack _ _ _ _ _ _ _ _ _ hh => simp [lengths hh]
  unfold two
  rw [← len]
  split
  · next h =>
      rw [score_step det e t hs h]
      omega
  · exact bipartite e

theorem no_machine [DecidableEq Q] {s : C} {R : C → C → Prop}
    (hn : ¬ ∃ t, TerminalAt R s t)
    (p : List Q) (hp : ∀ a, a ∈ p) (d : Q → Q)
    (run : List (Row C) → Q → Q) (q : Q) :
    ∃ x y, Edge s R x y ∧ readState d run q x = readState d run q y := by
  have ha : ∀ n, can R s n := fun n =>
    Classical.byContradiction (fun h => hn (ofGap h))
  exact collision (rich_of_prefixes (fun n => toTrace (ha n))) p hp d run q
#print axioms proper_two
#print axioms no_machine
end History
