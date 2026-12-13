import NatCodec
import FoldedTape

namespace NativeInput
open Machines FoldedTape NatCodec

def finiteInit (q : Table Q) (len : Nat) : Table (InitState Q len) :=
  TapePatterns.alphabetSum (finTable (len+1)) (TapePatterns.alphabetSum (finTable (len+1)) q)

def finiteState (q : Table Q) (len : Nat) : Table (State (InitState Q len)) :=
  TapePatterns.alphabetSum ⟨[()],by intro x; cases x; simp,inferInstance⟩
    (Machines.prod (finiteInit q len) boolTable)

def finiteCell (g : Table G) : Table (Cell G) := by
  let _ := g.eq
  let a := Machines.prod g (Machines.prod g boolTable)
  let f : G × G × Bool → Cell G := fun x => ⟨x.1,x.2.1,x.2.2⟩
  refine ⟨a.values.map f,?_,?_⟩
  · rintro ⟨p,n,o⟩
    exact List.mem_map.mpr ⟨(p,n,o),a.all _,rfl⟩
  · rintro ⟨p,n,o⟩ ⟨p',n',o'⟩
    exact decidable_of_iff (p=p' ∧ n=n' ∧ o=o') (by simp)

def sourceHalt (m : Source Q G) (input : List G) :=
  ∃ n, Frames.run (idealStep m) (inputStart m input) n = none

def bcl (q : Table Q) (g : Table G) (m : Source Q G) (input : List G) : Nat :=
  bclNumber (finiteState q input.length) (finiteCell g) (folded (preload m input))

def rc (q : Table Q) (g : Table G) (m : Source Q G) (input : List G) : Nat :=
  rcNumber (finiteState q input.length) (finiteCell g) (folded (preload m input))

def rs (q : Table Q) (g : Table G) (m : Source Q G) (input : List G) : Nat :=
  rsNumber (finiteState q input.length) (finiteCell g) (folded (preload m input))

theorem bcl_correct (q : Table Q) (g : Table G) (m : Source Q G) (input : List G) :
    natBCL (bcl q g m input) ↔ sourceHalt m input :=
  (nat_bcl_native ..).trans (blank_halting_iff_input m input)

theorem fc_correct (q : Table Q) (g : Table G) (m : Source Q G) (input : List G) :
    natFC (bcl q g m input) ↔ sourceHalt m input :=
  (nat_fc_native ..).trans (blank_halting_iff_input m input)

theorem rc_correct (q : Table Q) (g : Table G) (m : Source Q G) (input : List G) :
    natRC (rc q g m input) ↔ sourceHalt m input :=
  (nat_rc_native ..).trans (blank_halting_iff_input m input)

theorem rs_correct (q : Table Q) (g : Table G) (m : Source Q G) (input : List G) :
    natRS (rs q g m input) ↔ sourceHalt m input :=
  (nat_rs_native ..).trans (blank_halting_iff_input m input)

end NativeInput
