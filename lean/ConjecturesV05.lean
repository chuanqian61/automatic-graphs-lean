import StandardBC73
import StandardC2
import V05StrictFinal

/-! The three conjectures are made explicit, rather than only described as
corollaries of the numerical arithmetical hierarchy. -/
namespace V05
open A07Standard NatCodec Machines

theorem conjectures_7_1_to_7_3 :
    (¬ ComputablePred natRC ∧ ¬ ComputablePred natRS) ∧
    ((∀ (v : DFA Bool) (e : DFA (PadPair Bool)),
        regularColor v e → finiteColor v e) ∧
     (∀ (v : DFA Bool) (e : DFA (PadPair Bool)),
        finiteColor v e → boundedCliques v e) ∧ V05Strict.First ∧ V05Strict.Second) ∧
    ¬ ComputablePred natBCL :=
  ⟨⟨StandardC2.RC_undecidable, StandardC2.RS_undecidable⟩,
    V05Strict.full_chain, StandardBC73.BCL_undecidable⟩

#print axioms conjectures_7_1_to_7_3
end V05
