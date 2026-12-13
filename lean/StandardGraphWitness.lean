import StandardSource
import NativeInput

namespace A07Standard

noncomputable def witnessTable (A : Type) [Fintype A] : Machines.Table A := by
  classical
  exact ⟨(Finset.univ : Finset A).toList, fun x => by simp, inferInstance⟩

/-- Numeric output witnesses for the pinned standard halting predicate.
This theorem states correctness on every input, not Mathlib computability
of the two full table-generating functions. -/
theorem standard_numeric_witnesses :
    ∃ b c s : Nat → Nat, ∀ n,
       (halts n ↔ NatCodec.natBCL (b n)) ∧
       (halts n ↔ NatCodec.natFC (b n)) ∧
       (halts n ↔ NatCodec.natRC (c n)) ∧
       (halts n ↔ NatCodec.natRS (s n)) := by
  obtain ⟨Q,hQ,m,hm⟩ := universal_finite_source
  letI := hQ
  let qt := witnessTable Q
  let gt := witnessTable TapeAlphabet
  refine ⟨fun n => NativeInput.bcl qt gt m (inWord n),
    fun n => NativeInput.rc qt gt m (inWord n),
    fun n => NativeInput.rs qt gt m (inWord n),?_⟩
  intro n
  have h : NativeInput.sourceHalt m (inWord n) ↔ halts n := hm n
  exact ⟨(NativeInput.bcl_correct .. |>.trans h).symm,
    (NativeInput.fc_correct .. |>.trans h).symm,
    (NativeInput.rc_correct .. |>.trans h).symm,
    (NativeInput.rs_correct .. |>.trans h).symm⟩

#print axioms standard_numeric_witnesses
end A07Standard
