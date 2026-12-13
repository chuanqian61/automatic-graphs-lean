import FoldedTape

namespace FoldedTape
variable {Q G : Type}

/-- Closed supports include the start state and every successor, on every symbol. -/
structure ClosedSupport (m : Source Q G) (S : Q → Prop) : Prop where
  starts : S m.start
  closed : ∀ q g q' b d, S q → m.act q g = some (q',b,d) → S q'

/-- Restrict the computational tape machine to its closed support, without
    changing its tape alphabet, moves, halting, or input word. -/
def restrictSource (m : Source Q G) {S : Q → Prop} (hs : ClosedSupport m S) :
    Source {q : Q // S q} G where
  start := ⟨m.start,hs.starts⟩
  blank := m.blank
  act q g := match e : m.act q.1 g with
    | none => none
    | some (q',b,d) => some (⟨q',hs.closed _ _ _ _ _ q.2 e⟩,b,d)

def eraseState {S : Q → Prop} (z : ZConfig {q : Q // S q} G) : ZConfig Q G :=
  ⟨z.state.1,z.head,z.read⟩

theorem erase_step (m : Source Q G) {S : Q → Prop} (hs : ClosedSupport m S)
    (z : ZConfig {q : Q // S q} G) :
    (idealStep (restrictSource m hs) z).map eraseState = idealStep m (eraseState z) := by
  unfold idealStep
  change ((restrictSource m hs).act z.state (z.read z.head) |>.map _ |>.map eraseState) =
    (m.act z.state.1 (z.read z.head)).map _
  dsimp only [restrictSource]
  split <;> rename_i h <;> (conv => rhs; rw [h]) <;> rfl

theorem erase_run (m : Source Q G) {S : Q → Prop} (hs : ClosedSupport m S)
    (z : ZConfig {q : Q // S q} G) (n : Nat) :
    (Frames.run (idealStep (restrictSource m hs)) z n).map eraseState =
       Frames.run (idealStep m) (eraseState z) n := by
  induction n generalizing z with
  | zero => rfl
  | succ n ih =>
    have e := erase_step m hs z
    cases hr : idealStep (restrictSource m hs) z with
    | none =>
      simp only [hr,Option.map_none] at e
      simp [Frames.run,hr,← e]
    | some a =>
      simp only [hr,Option.map_some] at e
      simpa [Frames.run,hr,← e] using ih a

theorem restrict_halts_iff (m : Source Q G) {S : Q → Prop} (hs : ClosedSupport m S)
    (w : List G) :
    (∃ n, Frames.run (idealStep (restrictSource m hs)) (inputStart (restrictSource m hs) w) n = none) ↔
    (∃ n, Frames.run (idealStep m) (inputStart m w) n = none) := by
  apply exists_congr
  intro n
  have e := erase_run m hs (inputStart (restrictSource m hs) w) n
  change _ = Frames.run (idealStep m) (inputStart m w) n at e
  rw [← e]
  cases Frames.run (idealStep (restrictSource m hs)) (inputStart (restrictSource m hs) w) n <;> simp

#print axioms restrict_halts_iff
end FoldedTape
