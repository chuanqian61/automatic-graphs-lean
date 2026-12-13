import FoldedTape

namespace FoldedTape

/-- A fixed folded machine with the input already present on the positive track. -/
def directInput (m : Source Q G) (w : List G) : Tape.Config (State Q) (Cell G) :=
  ⟨[],.inr (m.start,false),⟨w.head?.getD m.blank,m.blank,true⟩,
    w.tail.map fun x => ⟨x,m.blank,false⟩⟩

theorem direct_cell (m : Source Q G) (w : List G) (i : Nat) :
    get (blank m.blank) (directInput m w) i = ⟨w[i]?.getD m.blank,m.blank,i == 0⟩ := by
  cases i with
  | zero => cases w <;> rfl
  | succ i =>
    cases w with
    | nil => rfl
    | cons x xs =>
      simp [get,directInput,List.getElem?_map]
      cases xs[i]? <;> rfl

theorem direct_represents (m : Source Q G) (w : List G) :
    Represents m (directInput m w) (inputStart m w) := by
  refine ⟨m.start,false,rfl,?_,?_⟩
  · intro i
    change (get (blank m.blank) (directInput m w) i).origin = _
    rw [direct_cell]
  · have hread (i : Int) :
        (expose m m.start false (directInput m w)).read i =
          inputRead m.blank w w.length i := by
      obtain ⟨t,j,rfl⟩ := coordinate_exists i
      rw [exposed_at_coord,direct_cell]
      cases t
      · by_cases hj : j < w.length
        · simp [select,coord,inputRead,hj]
        · simp [select,coord,inputRead,hj,List.getElem?_eq_none (Nat.le_of_not_gt hj)]
      · have hg : ¬ 0 ≤ -((j : Int)+1) := by omega
        simp [select,coord,inputRead,hg]
    change ZConfig.mk m.start 0 (inputRead m.blank w w.length) =
      ZConfig.mk m.start 0 (expose m m.start false (directInput m w)).read
    rw [funext hread]

theorem direct_halting_iff (m : Source Q G) (w : List G) :
    (∃ n, Frames.run (Tape.next (folded m)) (directInput m w) n = none) ↔
    ∃ n, Frames.run (idealStep m) (inputStart m w) n = none := by
  apply exists_congr
  intro n
  have hr := runs_simulate m n (direct_represents m w)
  cases ha : Frames.run (Tape.next (folded m)) (directInput m w) n <;>
    cases hb : Frames.run (idealStep m) (inputStart m w) n <;>
    simp_all [OptionRel]

#print axioms direct_halting_iff
end FoldedTape
