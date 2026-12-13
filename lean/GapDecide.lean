import GapBound
import Enumeration
namespace Gap.Mark
open Machines
variable {A : Type} (m : Mark A)

abbrev TestState := (m.S → Bool) × (m.S → Fin (m.cap + 2))

def clip (n : Nat) : Fin (m.cap+2) := ⟨min n (m.cap+1),by omega⟩

def profile (xs : List A) : m.TestState := (m.suffix xs, fun s => m.clip (m.count s xs))
def extend (z : m.TestState) (a : A) : m.TestState :=
  (fun s => z.1 (m.d.step s a), fun s =>
    m.clip ((z.2 (m.d.step s a)).val + (z.1 (m.d.step (m.mark s) a)).toNat))

theorem extend_profile (a : A) (xs : List A) :
    m.extend (m.profile xs) a = m.profile (a::xs) := by
  refine Prod.ext rfl ?_
  funext s
  apply Fin.ext
  change min (min (m.count (m.d.step s a) xs) (m.cap+1) +
    (m.valid s (a::xs)).toNat) (m.cap+1) = min (m.count s (a::xs)) (m.cap+1)
  rw [count_cons]; omega

def detector : DFA A :=
  ⟨m.TestState, Machines.prod (powers m.d.tab)
    (fnTable m.d.tab (finTable (m.cap+2)) 0),m.profile [],m.extend,
    fun z => decide (m.cap < (z.2 m.d.init).val)⟩

theorem detect (xs : List A) :
    acc m.detector xs.reverse ↔ m.cap < m.count m.d.init xs := by
  have h : xs.reverse.foldl m.extend (m.profile []) = m.profile xs := by
    induction xs with
    | nil => rfl
    | cons a xs ih => rw [List.reverse_cons,List.foldl_append,ih]; exact m.extend_profile _ _
  change decide (m.cap < ((xs.reverse.foldl m.extend (m.profile [])).2 m.d.init).val) = true ↔ _
  rw [decide_eq_true_eq,h]
  change m.cap < min (m.count _ _) (m.cap+1) ↔ _
  omega

def bounded (a : Table A) := !nonemptyFast a m.detector

theorem bounded_ok (a : Table A) : m.bounded a = true ↔ ∃ K, m.Bdd K := by
  rw [bounded,Bool.not_eq_true',← Bool.not_eq_true,nonemptyFast_correct]
  constructor
  · intro h
    exact ⟨m.cap,fun w => Nat.le_of_not_gt (fun ht => h ⟨_,(m.detect w).mpr ht⟩)⟩
  · rintro ⟨K,h⟩ ⟨u,hu⟩
    apply Nat.not_lt_of_ge (m.compress K h u.reverse)
    apply (m.detect _).mp
    simpa using hu
end Gap.Mark
