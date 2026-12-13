import StandardHalting
import NatUpper

namespace A07Standard

/-- A checkable numerical certificate. Neither the search nor correctness is
postulated for the graph targets; this structure records proof obligations. -/
structure Certificate (p : Nat → Prop) where
  test : Nat → Nat → Bool
  testComputable : Computable₂ test
  characterize : ∀ x, p x ↔ ∃ n, test x n = true

theorem Certificate.recursivelyEnumerable (c : Certificate p) : REPred p := by
  have h := (Partrec.rfind (c.testComputable.partrec.to₂)).dom_re
  apply h.of_eq
  intro n
  exact (Nat.rfind_dom.trans (by simp)).trans (c.characterize n).symm

def SigmaOneComplete (p : Nat → Prop) : Prop :=
  REPred p ∧ ∀ q : Nat → Prop, REPred q → Reduces q p

def PiOneComplete (p : Nat → Prop) : Prop :=
  REPred (fun n => ¬p n) ∧ ∀ q : Nat → Prop, REPred (fun n => ¬q n) → Reduces q p

def SigmaTwo (p : Nat → Prop) : Prop :=
  ∃ t : Nat × Nat × Nat → Bool, Computable t ∧
    ∀ x, p x ↔ ∃ k, ∀ n, t (x,k,n) = true

theorem Reduces.compose (hpq : Reduces p q) (hqr : Reduces q r) : Reduces p r := by
  obtain ⟨f,hf,ef⟩ := hpq
  obtain ⟨g,hg,eg⟩ := hqr
  exact ⟨g ∘ f,hg.comp hf,fun n => (ef n).trans (eg (f n))⟩

theorem Reduces.complement (hpq : Reduces p q) :
    Reduces (fun x => ¬p x) (fun x => ¬q x) := by
  obtain ⟨f,hf,e⟩ := hpq
  exact ⟨f,hf,fun n => not_congr (e n)⟩

theorem Reduces.notComputable (hpq : Reduces p q) (hp : ¬ComputablePred p) :
    ¬ComputablePred q := by
  intro hq
  obtain ⟨f,hf,e⟩ := hpq
  apply hp
  obtain ⟨g,hg,eg⟩ := ComputablePred.computable_iff.mp hq
  apply ComputablePred.computable_iff.mpr
  refine ⟨g ∘ f,hg.comp hf,?_⟩
  funext n
  change p n = (g (f n) = true)
  exact propext ((e n).trans (Iff.of_eq (congrFun eg (f n))))

theorem sigma_from_source (c : Certificate p) (h : Reduces halts p) :
    SigmaOneComplete p :=
  ⟨c.recursivelyEnumerable, fun _ hq => (fixedInput_manyOne hq).compose h⟩

theorem pi_complement_from_source (c : Certificate p) (h : Reduces halts p) :
    PiOneComplete (fun n => ¬p n) := by
  classical
  refine ⟨c.recursivelyEnumerable.of_eq (fun _ => not_not.symm),?_⟩
  intro q hq
  obtain ⟨f,hf,hpred⟩ := fixedInput_manyOne hq |>.compose h
  exact ⟨f,hf,fun n => not_not.symm.trans (not_congr (hpred n))⟩

theorem fc_upper_from_test
    (hc : Computable (fun p : Nat × Nat × Nat => NatUpper.testFC p.1 p.2.1 p.2.2)) :
    SigmaTwo NatCodec.natFC := ⟨_, hc, NatUpper.nat_fc_alternation⟩

/-- The final hierarchy statements follow after the independent numerical
compiler and verifier certificates have actually been constructed. -/
theorem assembled_after_certification
    (cB : Certificate NatCodec.natBCL) (cR : Certificate NatCodec.natRC)
    (cS : Certificate NatCodec.natRS) (u : SigmaTwo NatCodec.natFC)
    (hB : Reduces halts NatCodec.natBCL) (hF : Reduces halts NatCodec.natFC)
    (hR : Reduces halts NatCodec.natRC) (hS : Reduces halts NatCodec.natRS) :
    SigmaOneComplete NatCodec.natBCL ∧
    PiOneComplete (fun n => ¬NatCodec.natBCL n) ∧
    (¬ComputablePred NatCodec.natFC ∧ SigmaTwo NatCodec.natFC) ∧
    SigmaOneComplete NatCodec.natRC ∧ SigmaOneComplete NatCodec.natRS :=
  ⟨sigma_from_source cB hB, pi_complement_from_source cB hB,
    ⟨hF.notComputable fixedInput_notComputable,u⟩,
    sigma_from_source cR hR, sigma_from_source cS hS⟩

end A07Standard
