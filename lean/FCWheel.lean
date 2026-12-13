import FCGirth

namespace FCWheel
open FCGirth

/-- Odd polygon with an infinite ray attached at 2r. -/
def Step (r x y : ℕ) : Prop := y = x+1 ∨ x = y+1 ∨ (x = 0 ∧ y = 2*r) ∨ (y = 0 ∧ x = 2*r)

def Lift (r x y : ℕ) (d : ℤ) : Prop :=
  ∃ t : ℤ, d = (y : ℤ) - (x : ℤ) + t * (2*(r : ℤ)+1)

theorem stepLift {r x y : ℕ} (h : Step r x y) : Lift r x y 1 ∨ Lift r x y (-1) := by
  rcases h with h|h|⟨h,h'⟩|⟨h,h'⟩
  · exact Or.inl ⟨0,by rw [Int.zero_mul]; omega⟩
  · exact Or.inr ⟨0,by rw [Int.zero_mul]; omega⟩
  · exact Or.inr ⟨-1,by rw [Int.neg_one_mul]; omega⟩
  · exact Or.inl ⟨1,by rw [Int.one_mul]; omega⟩

theorem combine {r x y z : ℕ} {d e : ℤ} (h : Lift r x y d) (h' : Lift r y z e) :
    Lift r x z (d+e) := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := h'
  exact ⟨a+b, by rw [Int.add_mul]; omega⟩

theorem lift {r x y n : ℕ} (w : Walk (Step r) n x y) :
    ∃ d : ℤ, Lift r x y d ∧ -(n : ℤ) ≤ d ∧ d ≤ n ∧ d % 2 = (n : ℤ) % 2 := by
  induction w with
  | nil x => exact ⟨0,⟨0,by rw [Int.zero_mul]; omega⟩, by omega, by omega, rfl⟩
  | step a b ih =>
    obtain ⟨d,hd,hl,hu,hp⟩ := ih
    rcases stepLift b with he|he
    · exact ⟨_,combine hd he,by omega,by omega,by omega⟩
    · exact ⟨_,combine hd he,by omega,by omega,by omega⟩

theorem safe (r : ℕ) : FCGirth.Safe (Step r) (2*r+1) := by
  intro n x w hn
  obtain ⟨d,⟨t,ht⟩,hl,hu,hp⟩ := lift w
  have hf : 0 ≤ 2*(r : ℤ)+1 := by omega
  by_cases h : 1 ≤ t
  · have he := Int.mul_le_mul_of_nonneg_right h hf
    rw [Int.one_mul] at he
    omega
  by_cases h' : t ≤ -1
  · have he := Int.mul_le_mul_of_nonneg_right h' hf
    rw [Int.neg_one_mul] at he
    omega
  have hh : t = 0 := by omega
  rw [hh,Int.zero_mul] at ht
  omega

#print axioms safe
end FCWheel
