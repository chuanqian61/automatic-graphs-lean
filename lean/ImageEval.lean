import DFAImage

namespace IndependentImage
open Machines

def start (d : DFAImage) : Nat := d.initial % (d.statesMinusOne+1)
def next (d : DFAImage) (q x : Nat) : Nat :=
  ((d.transition[q]?.getD [])[x]?.getD 0) % (d.statesMinusOne+1)
def accept (d : DFAImage) (w : List Nat) : Bool :=
  d.final[(w.foldl (next d) (start d))]?.getD false

theorem fold_eq (a : Table A) (d : DFAImage) (q : Fin (d.statesMinusOne+1)) (w : List A) :
    ((w.foldl (importImage a d).step q).val) =
    (w.map (alphabetIndex a)).foldl (next d) q.val := by
  induction w generalizing q with
  | nil => rfl
  | cons b w ih =>
    simp only [List.map_cons,List.foldl_cons]
    rw [ih]
    rfl

theorem accept_correct (a : Table A) (d : DFAImage) (w : List A) :
    accept d (w.map (alphabetIndex a)) = true ↔ acc (deserializeDFA a d) w := by
  unfold accept acc
  change _ = true ↔ d.final[(w.foldl (importImage a d).step (importImage a d).init).val]?.getD false = true
  rw [fold_eq]
  rfl

#print axioms accept_correct

end IndependentImage
