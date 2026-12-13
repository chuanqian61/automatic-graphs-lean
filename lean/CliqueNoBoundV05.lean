import StrictHierarchyV05

namespace V05
open A07Standard NatCodec

/-- Uniform selection of an absent size for each bounded input would decide BCL.
The verifier index n tests the actual size n+1. -/
theorem no_computable_absent_size :
    ¬ ∃ f : Nat → Nat, Computable f ∧
      ∀ c, natBCL c → PrimClique.test (c,f c) = true := by
  rintro ⟨f,hf,ok⟩
  apply StandardBC73.BCL_undecidable
  apply ComputablePred.computable_iff.mpr
  refine ⟨fun c => PrimClique.test (c,f c),
    PrimClique.test_prim.to_comp.comp (Computable.id.pair hf),?_⟩
  funext c
  apply propext
  exact ⟨ok c,fun h => (PrimClique.cert.characterize c).2 ⟨f c,h⟩⟩

/-- No complete recursively enumerable refutation of finite clique boundedness. -/
theorem unbounded_cliques_not_RE : ¬ REPred (fun c => ¬ natBCL c) :=
  fun h => notHalts_not_RE (re_pull StandardBC73.toBCL.complement h)

theorem no_complete_unbounded_certificate :
    ¬ Nonempty (Certificate (fun c => ¬ natBCL c)) :=
  fun ⟨c⟩ => unbounded_cliques_not_RE c.recursivelyEnumerable

#print axioms no_computable_absent_size
#print axioms no_complete_unbounded_certificate
end V05
