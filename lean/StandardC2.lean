import WireC2
namespace StandardC2
open A07Standard WireInput Machines FoldedTape NatCodec C2Fixed WireC2 PrimWire
attribute [local irreducible] WireC2.graphId WireC2.sepId WireC2.tapeFlat NatCodec.natRC NatCodec.natRS WireC2.promise
set_option maxHeartbeats 800000

def Joint (p : Nat → Prop) : Prop :=
  ∃ (V : DFA Bool) (f : Nat → Flat) (c : List Bool → Fin 2), Primrec f ∧ ∀ n,
    promise (graphId V (f n)) c ∧ (p n ↔ natRC (graphId V (f n))) ∧ (p n ↔ natRS (sepId (f n)))

theorem using_tape (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (s : Nat → Tape.Config Q G)
    (hs : Primrec (fun n => (Tape.encode (s n)).map (alphabetIndex (TapePatterns.symbolAlphabet q g)))) :
    Joint (fun n => SeededReductions.haltsAt m (s n)) := by
  refine ⟨colorVertexFixed q g,_,seedTwoColorFixed q g,(tapeFlat_prim q g m).comp hs,?_⟩
  intro n
  have h := WireC2.correctness q g m (s n)
  exact ⟨h.1,h.2.1.symm,h.2.2.symm⟩

theorem Joint.congr {p q : Nat → Prop} (hp : Joint p) (h : ∀ n, p n ↔ q n) : Joint q :=
  (funext (fun n => propext (h n)) : p=q) ▸ hp

theorem simultaneous : Joint halts := by
  obtain ⟨Q,hQ,m,hm⟩ := universal_finite_source
  letI := hQ
  let q := fixedState (witnessTable Q)
  let g := NativeInput.finiteCell (witnessTable TapeAlphabet)
  let a := TapePatterns.symbolAlphabet q g
  have h := using_tape q g (folded m) (fun n => directInput m (inWord n))
    (inputCodes_prim a m)
  exact h.congr (fun n => (direct_halting_iff m (inWord n)).trans (hm n))

theorem toRC : Reduces halts natRC := by
  obtain ⟨V,f,_,hf,h⟩ := simultaneous
  exact ⟨graphId V ∘ f,((graphId_prim V).comp hf).to_comp,fun n => (h n).2.1⟩

theorem toRS : Reduces halts natRS := by
  obtain ⟨_,f,_,hf,h⟩ := simultaneous
  exact ⟨sepId ∘ f,(sepId_prim.comp hf).to_comp,fun n => (h n).2.2⟩

theorem RC_hard : ∀ p : Nat → Prop, REPred p → Reduces p natRC :=
  fun _ hp => (fixedInput_manyOne hp).compose toRC

theorem RS_hard : ∀ p : Nat → Prop, REPred p → Reduces p natRS :=
  fun _ hp => (fixedInput_manyOne hp).compose toRS

theorem RC_undecidable : ¬ ComputablePred natRC :=
  toRC.notComputable fixedInput_notComputable

theorem RS_undecidable : ¬ ComputablePred natRS :=
  toRS.notComputable fixedInput_notComputable

#print axioms simultaneous
#print axioms RC_hard
#print axioms RS_hard
#print axioms RC_undecidable
#print axioms RS_undecidable
end StandardC2
