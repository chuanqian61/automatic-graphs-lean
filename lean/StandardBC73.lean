import WirePromise

namespace StandardBC73
open A07Standard WireInput Machines FoldedTape NatCodec BC73Raw
attribute [local irreducible] PrimBC73.numeric NatCodec.natBCL NatCodec.natFC WirePromise.promised
set_option maxHeartbeats 750000

def Joint (p : Nat → Prop) : Prop :=
  ∃ f : Nat → Nat, Primrec f ∧ ∀ n,
    WirePromise.promised (f n) ∧ (p n ↔ natBCL (f n)) ∧ (p n ↔ natFC (f n))

theorem combine {p : Nat → Prop} {f : List Nat → Nat} {g : Nat → List Nat}
    (hp : Primrec f) (hg : Primrec g)
    (hs : ∀ w, WirePromise.promised (f w))
    (h : ∀ n, (natBCL (f (g n)) ↔ p n) ∧ (natFC (f (g n)) ↔ p n)) :
    Joint p := ⟨f ∘ g,hp.comp hg,fun n => ⟨hs _,(h n).1.symm,(h n).2.symm⟩⟩

theorem using_tape (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (s : Nat → Tape.Config Q G)
    (hs : Primrec (fun n => (Tape.encode (s n)).map (alphabetIndex (TapePatterns.symbolAlphabet q g)))) :
    Joint (fun n => SeededReductions.haltsAt m (s n)) := by
  let a := TapePatterns.symbolAlphabet q g
  exact combine (PrimBC73.numeric_prim a (letterAlphabet a) (TapePatterns.configDFA q g)
    (TapePatterns.stepDFA q g m)) hs
    (WirePromise.numeric_promised q g m) (fun n => PrimBC73.correctness q g m (s n))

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

theorem toBCL : Reduces halts natBCL := by
  obtain ⟨f,hf,h⟩ := simultaneous
  exact ⟨f,hf.to_comp,fun n => (h n).2.1⟩

theorem toFC : Reduces halts natFC := by
  obtain ⟨f,hf,h⟩ := simultaneous
  exact ⟨f,hf.to_comp,fun n => (h n).2.2⟩

theorem BCL_hard : ∀ p : Nat → Prop, REPred p → Reduces p natBCL :=
  fun _ hp => (fixedInput_manyOne hp).compose toBCL

theorem BCL_undecidable : ¬ ComputablePred natBCL :=
  toBCL.notComputable fixedInput_notComputable

theorem FC_undecidable : ¬ ComputablePred natFC :=
  toFC.notComputable fixedInput_notComputable

#print axioms simultaneous
#print axioms BCL_hard
#print axioms BCL_undecidable
#print axioms FC_undecidable
end StandardBC73
