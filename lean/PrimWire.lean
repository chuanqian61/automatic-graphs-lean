import Mathlib.Computability.Partrec
import ImageEval

namespace PrimWire
open Machines

abbrev Flat := Nat × Nat × List (List Nat) × List Bool
def asImage (f : Flat) : DFAImage := ⟨f.1,f.2.1,f.2.2.1,f.2.2.2⟩
def fromImage (f : DFAImage) : Flat := ⟨f.statesMinusOne,f.initial,f.transition,f.final⟩

def start (f : Flat) : Nat := f.2.1 % (f.1+1)
def next (f : Flat) (qx : Nat × Nat) : Nat :=
  ((f.2.2.1[qx.1]?.getD [])[qx.2]?.getD 0) % (f.1+1)
def accept (p : Flat × List Nat) : Bool :=
  p.1.2.2.2[(p.2.foldl (fun q a => next p.1 (q,a)) (start p.1))]?.getD false

theorem start_prim : Primrec start := by
  unfold start
  exact Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) (Primrec.succ.comp Primrec.fst)

theorem next_prim : Primrec₂ next := by
  unfold Primrec₂ next
  apply Primrec.nat_mod.comp
  · apply Primrec.option_getD.comp _ (Primrec.const 0)
    apply Primrec.list_getElem?.comp _ (Primrec.snd.comp Primrec.snd)
    apply Primrec.option_getD.comp _ (Primrec.const [])
    exact Primrec.list_getElem?.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.fst.comp Primrec.snd)
  · exact Primrec.succ.comp (Primrec.fst.comp Primrec.fst)

theorem accept_prim : Primrec accept := by
  unfold accept
  apply Primrec.option_getD.comp _ (Primrec.const false)
  apply Primrec.list_getElem?.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact Primrec.list_foldl Primrec.snd (start_prim.comp Primrec.fst)
    ((next_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂)

theorem accept_computable : Computable accept := accept_prim.to_comp

theorem accept_correct (a : Table A) (d : DFAImage) (w : List A) :
    accept (fromImage d,w.map (alphabetIndex a)) = true ↔ acc (deserializeDFA a d) w :=
  IndependentImage.accept_correct a d w

end PrimWire
