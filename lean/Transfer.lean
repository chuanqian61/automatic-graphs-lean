import Rank
import History
namespace Transfer
open Slots History
variable {C : Type}

theorem trace_iff (R : C → C → Prop) (s : C) (n : Nat) :
    Walk (· = s) R n ↔ can R s n := by
  constructor
  · rintro ⟨f,eq,h⟩
    subst s
    induction n generalizing f with
    | zero => trivial
    | succ n ih =>
      exact ⟨f 1,h 0 (by omega),ih (fun i => f (i+1)) (fun i hi => h (i+1) (by omega))⟩
  · exact toTrace

theorem exactTime {s : C} {R : C → C → Prop} (det : ∀ a b c, R a b → R a c → b=c)
    (t : Nat) (ht : TerminalAt R s t) :
    Clique (· = s) R (t+1) ∧ Colored (· = s) R (t+1) ∧
    ¬ Colored (· = s) R t ∧ (∀ n, Clique (· = s) R n → n ≤ t+1) := by
  obtain ⟨h1,h2⟩ := noMore det ht
  rw [equivalence,exactColors,exactColors,threshold,trace_iff,trace_iff]
  exact ⟨h1,h2,fun h => h h1,h2⟩

theorem reduction (s : C) (R : C → C → Prop) (det : ∀ a b c, R a b → R a c → b=c) :
    (Bounded (· = s) R ↔ ∃ t, TerminalAt R s t) ∧
    ((∃ k, Colored (· = s) R k) ↔ ∃ t, TerminalAt R s t) := by
  have h : (∃ k, ¬Walk (· = s) R k) ↔ ∃ t, TerminalAt R s t := by
    constructor
    · rintro ⟨k,hk⟩
      rw [trace_iff] at hk
      exact ofGap hk
    · rintro ⟨t,ht⟩
      exact ⟨t+1,fun hw => (noMore det ht).2 ((trace_iff R s _).mp hw)⟩
  exact ⟨(bounded_iff _ _).trans h,(exists_congr (exactColors _ _)).trans h⟩

-- Logical classes defined by finite Boolean operations and predecessors.
inductive Test where
  | domain
  | neg (a : Test)
  | both (a b : Test)
  | pred (a : Test)

def eval (I : C → Prop) (R : C → C → Prop) : Test → Slots.Row C → Prop
  | .domain, x => Legal I x
  | .neg a, x => ¬ eval I R a x
  | .both a b, x => eval I R a x ∧ eval I R b x
  | .pred a, x => ∃ y, eval I R a y ∧ Links R y x

def layerCode : Nat → Test
  | 0 => .domain
  | k+1 => .both .domain (.pred (layerCode k))

theorem layerCorrect (I : C → Prop) (R : C → C → Prop) (k : Nat) (x : Slots.Row C) :
    eval I R (layerCode k) x ↔ level I R k x := by
  induction k generalizing x with
  | zero => rfl
  | succ n ih => simp only [layerCode,eval,level,ih]
def colorCode (k : Nat) := Test.both (layerCode k) (.neg (layerCode (k+1)))
theorem classCorrect (I : C → Prop) (R : C → C → Prop) (k : Nat) (x : Slots.Row C) :
    eval I R (colorCode k) x ↔ stratum I R k x := by
  simp only [colorCode,eval,layerCorrect,stratum]

-- A finite family of executable syntax trees, each compiled by FO closure.
def byTests (I : C → Prop) (R : C → C → Prop) (n : Nat) :=
  ∃ f : Nat → Test,
    (∀ x, Legal I x → ∃ k, k<n ∧ eval I R (f k) x) ∧
    ∀ k, k<n → ∀ x y, eval I R (f k) x → eval I R (f k) y → Adj R x y → False

theorem testExact (I : C → Prop) (R : C → C → Prop) (n : Nat) :
    byTests I R n ↔ ¬ Walk I R n := by
  constructor
  · rintro ⟨f,hc,hn⟩
    apply (exactColors I R n).mp
    classical
    have hh : ∀ x, ∃ k, Legal I x → k<n ∧ eval I R (f k) x := by
      intro x
      by_cases hv : Legal I x
      · obtain ⟨k,h1,h2⟩ := hc x hv
        exact ⟨k,fun _ => ⟨h1,h2⟩⟩
      · exact ⟨0,fun h => False.elim (hv h)⟩
    let g := fun x => Classical.choose (hh x)
    have hg : ∀ x, Legal I x → g x<n ∧ eval I R (f (g x)) x :=
      fun x => Classical.choose_spec (hh x)
    refine ⟨g,fun x hx => (hg x hx).1,?_⟩
    intro x y hx hy e eq
    exact hn (g y) (hg y hy).1 x y (eq ▸ (hg x hx).2) (hg y hy).2 e
  · intro hn
    refine ⟨colorCode,?_,?_⟩
    · intro x hx
      obtain ⟨k,lt,hs,_⟩ := partition hn hx
      exact ⟨k,lt,(classCorrect _ _ _ _).mpr hs⟩
    · intro k _ x y ha hb
      exact independent ((classCorrect _ _ _ _).mp ha) ((classCorrect _ _ _ _).mp hb)

-- A generic predicate family on the ambient domain. No symmetry assumption needed.
variable {V : Type}
def Cover (P : (V → Prop) → Prop) (E : V → V → Prop) (n : Nat) :=
  ∃ f : Nat → V → Prop, (∀ i, i<n → P (f i)) ∧ (∀ x, ∃ i, i<n ∧ f i x) ∧
    ∀ i, i<n → ∀ x y, f i x → f i y → ¬E x y
def Diag (P : (V → Prop) → Prop) (E : V → V → Prop) (n : Nat) :=
  ∃ a b : Nat → V → Prop, (∀ i, i<n → P (a i) ∧ P (b i)) ∧
    (∀ x, ∃ i, i<n ∧ a i x ∧ b i x) ∧ ∀ i, i<n → ∀ x y, a i x → b i y → ¬E x y
theorem diagonal {P : (V → Prop) → Prop}
    (closed : ∀ a b, P a → P b → P (fun x => a x ∧ b x))
    (E : V → V → Prop) (n : Nat) :
    Diag P E n ↔ Cover P E n := by
  constructor
  · rintro ⟨a,b,h,h1,h2⟩
    exact ⟨fun i x => a i x ∧ b i x, fun i hi => closed _ _ (h i hi).1 (h i hi).2,
      h1, fun i hi x y ha hb => h2 i hi x y ha.1 hb.2⟩
  · rintro ⟨f,h,h1,h2⟩
    refine ⟨f,f,fun i hi => ⟨h i hi,h i hi⟩,?_,h2⟩
    intro x
    obtain ⟨i,hi,hf⟩ := h1 x
    exact ⟨i,hi,hf,hf⟩

-- Exact coding for the reverse separation with n rectangles.
def Avoid (P : (V → Prop) → Prop) (E : V → V → Prop) (n : Nat) :=
  ∃ a b : Nat → V → Prop, (∀ i, i<n → P (a i) ∧ P (b i)) ∧
    (∀ i, i<n → ∀ x, a i x → ¬b i x) ∧
    ∀ x y, E x y → ∃ i, i<n ∧ a i x ∧ b i y

theorem bits {P : (V → Prop) → Prop} (neg : ∀ a, P a → P (fun x => ¬ a x))
    (E : V → V → Prop) (n : Nat) :
    Avoid P E n ↔ ∃ a : Nat → V → Prop,
      (∀ i, i<n → P (a i)) ∧ ∀ x y, E x y → ∃ i, i<n ∧ a i x ∧ ¬a i y := by
  constructor
  · rintro ⟨a,b,h,hd,he⟩
    refine ⟨a,fun i hi => (h i hi).1,?_⟩
    intro x y e
    obtain ⟨i,hi,hx,hy⟩ := he x y e
    exact ⟨i,hi,hx,fun h' => hd i hi y h' hy⟩
  · rintro ⟨a,h,he⟩
    exact ⟨a,fun i x => ¬a i x,fun i hi => ⟨h i hi,neg _ (h i hi)⟩,
      fun _ _ _ g ng => ng g,he⟩
#print axioms reduction
#print axioms exactTime
#print axioms testExact
#print axioms diagonal
#print axioms bits
end Transfer
