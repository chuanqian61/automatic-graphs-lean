import Decision

namespace Gap
open Machines
variable {A : Type}

/-- Place one mark at a cut (before a letter or at the very end). -/
structure Mark (A : Type) where
  d : DFA A
  mark : d.S → d.S

namespace Mark
variable (m : Mark A)

abbrev S := m.d.S
def suffix (xs : List A) (p : m.S) : Bool := m.d.out (xs.foldl m.d.step p)
def valid (p : m.S) (xs : List A) : Bool := m.suffix xs (m.mark p)
def marks (p : m.S) (xs : List A) : List (m.S × (m.S → Bool)) :=
  let rest := match xs with
    | [] => []
    | a :: ys => marks (m.d.step p a) ys
  if m.valid p xs then (p,m.suffix xs)::rest else rest

def count (p : m.S) (xs : List A) := (m.marks p xs).length
def Bdd (K : Nat) := ∀ xs, m.count m.d.init xs ≤ K

theorem count_cons (p : m.S) (a : A) (xs : List A) :
    m.count p (a::xs) = m.count (m.d.step p a) xs + (m.valid p (a::xs)).toNat := by
  unfold count
  rw [marks]
  cases m.valid p (a::xs) <;> simp

theorem count_nil (p : m.S) : m.count p [] = (m.valid p []).toNat := by
  unfold count
  rw [marks]
  cases m.valid p [] <;> simp

theorem count_mono (p : m.S) (u v : List A) :
    m.count (u.foldl m.d.step p) v ≤ m.count p (u++v) := by
  induction u generalizing p with
  | nil => exact Nat.le_refl _
  | cons a u ih =>
    rw [List.foldl_cons,List.cons_append,count_cons]
    exact Nat.le_trans (ih _) (Nat.le_add_right _ _)

theorem locate (p s : m.S) (f : m.S → Bool) (xs : List A) (h : (s,f) ∈ m.marks p xs) :
    ∃ u v : List A, xs=u++v ∧ u.foldl m.d.step p = s ∧ m.suffix v = f := by
  induction xs generalizing p with
  | nil =>
    rw [marks] at h
    split at h
    · simp at h; exact ⟨[],[],rfl,h.1.symm,h.2.symm⟩
    · contradiction
  | cons a xs ih =>
    have step : (s,f) ∈ m.marks (m.d.step p a) xs →
        ∃ u v : List A, a::xs=u++v ∧ u.foldl m.d.step p = s ∧ m.suffix v = f := by
      intro hh
      obtain ⟨u,v,he,hh,hf⟩ := ih _ hh
      exact ⟨a::u,v,by simp [he],hh,hf⟩
    rw [marks] at h
    split at h
    · rcases List.mem_cons.mp h with h | h
      · cases h; exact ⟨[],_,rfl,rfl,rfl⟩
      · exact step h
    · exact step h

theorem pump (p : m.S) (a : A) (u v : List A)
    (loop : u.foldl m.d.step (m.d.step p a) = p)
    (same : m.suffix (a::u++v) = m.suffix v)
    (hit : m.valid p (a::u++v) = true) (n : Nat) :
    ∃ w, m.suffix w = m.suffix v ∧ n ≤ m.count p w := by
  induction n with
  | zero => exact ⟨v,rfl,Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨w,hw,hn⟩ := ih
    have eq : m.suffix (a::u++w) = m.suffix (a::u++v) := by
      funext t
      simpa only [suffix,List.foldl_append] using congrFun hw ((a::u).foldl m.d.step t)
    have h : m.valid p (a::u++w) = true := (congrFun eq (m.mark p)).trans hit
    have hm := m.count_mono (m.d.step p a) u w
    rw [loop] at hm
    refine ⟨a::u++w,eq.trans same,?_⟩
    rw [List.cons_append] at h
    rw [List.cons_append,count_cons,h]
    exact Nat.succ_le_succ (Nat.le_trans hn hm)

theorem distinct (K : Nat) (xs : List A) (p : m.S)
    (h : ∀ v, m.count p v ≤ K) : (m.marks p xs).Nodup := by
  induction xs generalizing p with
  | nil => rw [marks]; split <;> simp
  | cons a xs ih =>
    have hh := ih (m.d.step p a) (fun v =>
      Nat.le_trans (m.count_mono p [a] v) (h (a::v)))
    rw [marks]
    split
    · rename_i hit
      refine List.nodup_cons.mpr ⟨?_,hh⟩
      intro hm
      obtain ⟨u,v,he,hl,hs⟩ := m.locate _ _ _ _ hm
      subst xs
      obtain ⟨w,_,hn⟩ := m.pump p a u v hl hs.symm hit (K+1)
      exact Nat.not_succ_le_self _ (Nat.le_trans hn (h w))
    · exact hh

def q := m.d.tab.values.length
def cap := m.q * 2^m.q

theorem bits_length {Q : Type} [DecidableEq Q] (l : List Q) :
    (bits l).length = 2^l.length := by
  induction l with
  | nil => simp [bits]
  | cons a l ih =>
    rw [bits,List.length_cons,Nat.pow_succ,← ih]
    generalize bits l = xs
    clear ih
    induction xs with
    | nil => simp
    | cons b xs h =>
      rw [List.flatMap_cons,List.length_append,List.length_map,h]
      simp only [List.length_cons,List.length_nil]; omega

theorem prod_length {P Q : Type} (a : Table P) (b : Table Q) :
    (Machines.prod a b).values.length = a.values.length * b.values.length := by
  simp only [Machines.prod]
  induction a.values with
  | nil => simp
  | cons x xs h => simp [h,Nat.succ_mul,Nat.add_comm]

theorem compress (K : Nat) (h : m.Bdd K) : m.Bdd m.cap := by
  intro w
  let a := Machines.prod m.d.tab (powers m.d.tab)
  letI := a.eq
  have hh := Checks.pigeonBound (p:=a.values) (m.distinct K w m.d.init h) (fun i _ => a.all i)
  rw [prod_length] at hh
  letI := m.d.tab.eq
  change (m.marks _ _).length ≤ m.q * (bits m.d.tab.values).length at hh
  rw [bits_length] at hh
  exact hh

end Mark
end Gap
