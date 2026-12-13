import FixedBlocks
import ShiftRaw
import CliqueDecision

namespace NoPadding
open Machines
def rejectPads (d : DFA (A × A)) : DFA (Option A × Option A) :=
  ⟨Option d.S, FixedBlocks.optional d.tab, some d.init,
    fun s p => match s,p with
      | some q,(some a,some b) => some (d.step q (a,b))
      | _,_ => none,
    fun s => match s with
      | none => false
      | some q => d.out q⟩

theorem fold_dead (d : DFA (A × A)) (xs : List (Option A × Option A)) :
    xs.foldl (rejectPads d).step none = none := by
  induction xs with
  | nil => rfl
  | cons a l ih => exact ih

theorem padded_accept (d : DFA (A × A)) (x y : List A) :
    acc (rejectPads d) (zipPad x y) ↔ x.length = y.length ∧ acc d (x.zip y) := by
  have aux (q : d.S) (x y : List A) :
      (rejectPads d).out ((zipPad x y).foldl (rejectPads d).step (some q)) = true ↔
        x.length = y.length ∧ d.out ((x.zip y).foldl d.step q) = true := by
    induction x generalizing y q with
    | nil =>
      cases y with
      | nil => simp [zipPad, rejectPads]
      | cons b ys =>
        rw [zipPad, List.foldl_cons]
        change (rejectPads d).out ((zipPad [] ys).foldl (rejectPads d).step none) = true ↔ _
        rw [fold_dead]
        simp [rejectPads]
    | cons a xs ih =>
      cases y with
      | nil =>
        rw [zipPad, List.foldl_cons]
        change (rejectPads d).out ((zipPad xs []).foldl (rejectPads d).step none) = true ↔ _
        rw [fold_dead]
        simp [rejectPads]
      | cons b ys =>
        rw [zipPad, List.foldl_cons]
        change (rejectPads d).out ((zipPad xs ys).foldl (rejectPads d).step (some (d.step q (a,b)))) = true ↔ _
        simpa using ih (d.step q (a,b)) ys
  exact aux d.init x y

theorem shift_pad_language (x y : List Bool) :
    acc (rejectPads ShiftRaw.symCompiler) (zipPad x y) ↔ ShiftRaw.adjacent x y :=
  (padded_accept _ _ _).trans (ShiftRaw.shiftAccept x y).symm


theorem shift_has_two_not_three :
    hasClique boolTable ShiftRaw.vertexMachine (rejectPads ShiftRaw.symCompiler) 2 = true ∧
      hasClique boolTable ShiftRaw.vertexMachine (rejectPads ShiftRaw.symCompiler) 3 = false := by
  constructor
  · apply (hasClique_correct ..).mpr
    obtain ⟨x,y,h⟩ := ShiftRaw.shift_edge_exists
    obtain ⟨hx,hy⟩ := ShiftRaw.edges_on_vertices h
    let ws : Fin 2 → List Bool := fun i => if i.val = 0 then x else y
    refine ⟨ws,?_,?_⟩
    · intro i
      by_cases hi : i.val = 0 <;> simp [ws,hi,hx,hy]
    · intro i j hij
      have hi : i.val = 0 := by omega
      have hj : j.val ≠ 0 := by omega
      have hn : x ≠ y := by
        intro eq
        subst y
        exact ShiftRaw.triangle_free h h h
      exact ⟨by simp [ws,hi,hj,hn],by simpa [ws,hi,hj] using (shift_pad_language x y).2 h⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨ws,_,he⟩ := (hasClique_correct ..).1 h
    have p := (shift_pad_language _ _).1 (he 0 1 (by decide)).2
    have q := (shift_pad_language _ _).1 (he 1 2 (by decide)).2
    have s := (shift_pad_language _ _).1 (he 0 2 (by decide)).2
    have ss : ShiftRaw.adjacent (ws 2) (ws 0) := Or.comm.mp s
    exact ShiftRaw.triangle_free p q ss

end NoPadding
