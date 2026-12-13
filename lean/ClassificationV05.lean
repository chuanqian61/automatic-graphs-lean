import StandardBCL
import StrongC2
import PrimRegular
import PrimFiniteColorFinal
import V05StrictFinal
import FCFIN
import FCComplete

/-! The verified classification of all four numerical decision problems.
Optional strengthened constructions are not premises here. -/
namespace V05
open A07Standard NatCodec

def CompleteTwo (p : Nat → Prop) :=
  SigmaTwo p ∧ ∀ q : Nat → Prop, SigmaTwo q → Reduces q p

theorem RC_sigma_complete : SigmaOneComplete natRC :=
  sigma_from_source FlatRS.rcCertificate StandardC2.toRC

theorem RS_sigma_complete : SigmaOneComplete natRS :=
  sigma_from_source FlatRS.rsCertificate StandardC2.toRS

theorem by_FIN (h : Reduces FCFIN.FIN natFC) : CompleteTwo natFC :=
  ⟨PrimFiniteColor.fc_sigmaTwo, fun _ hp => (FCFIN.fin_hard hp).compose h⟩

theorem all_cases_from_FC (h : Reduces FCFIN.FIN natFC) :
    SigmaOneComplete natBCL ∧ PiOneComplete (fun n => ¬ natBCL n) ∧
    CompleteTwo natFC ∧ SigmaOneComplete natRC ∧ SigmaOneComplete natRS ∧
    V05Strict.First ∧ V05Strict.Second :=
  ⟨PrimClique.bcl_sigma_complete, PrimClique.unbounded_pi_complete, by_FIN h,
    RC_sigma_complete, RS_sigma_complete, V05Strict.witnessed.1, V05Strict.witnessed.2⟩

theorem main_classifications :
    SigmaOneComplete natBCL ∧ PiOneComplete (fun n => ¬ natBCL n) ∧
    CompleteTwo natFC ∧ SigmaOneComplete natRC ∧ SigmaOneComplete natRS ∧
    V05Strict.First ∧ V05Strict.Second :=
  all_cases_from_FC FCComplete.fin_reduces

#print axioms main_classifications
end V05
