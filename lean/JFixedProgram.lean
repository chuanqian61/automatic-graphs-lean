import JProgram
import JPaint

namespace JFixedProgram
open Machines SerializedReductions FCPaintIndex WireC2 JRealized
open A07Standard NatCodec PrimWire

def output (v : DFA Bool) (z d : ℕ) (e : Flat) (p : Prop) : Prop :=
  (∃ g, interpretGraph (graphId v e) = some g ∧
     WirePromise.simple (vertex g) (edge g) ∧ Supplied g 2 z) ∧
  parsedBound (graphId v e) d p ∧ StrongC2.fixedRS e ∧
  (p → StrongC2.two v e) ∧ (p ↔ natRC (graphId v e)) ∧ (p ↔ natRS (sepId e))

/-- Both the regular vertex set and the program under the coloring promise
  can be fixed before the recursively enumerable predicate is chosen. -/
theorem linear :
    ∃ (v : DFA Bool) (z d : ℕ), 0 < d ∧
      (∃ f : ℕ → Flat, Primrec f ∧ Primrec (fun n => (graphId v (f n),z)) ∧
        ∀ n, output v z d (f n) (halts n)) ∧
      ∀ p : ℕ → Prop, REPred p → ∃ f : ℕ → Flat, Computable f ∧
        Computable (fun n => (graphId v (f n),z)) ∧ ∀ n, output v z d (f n) (p n) := by
  obtain ⟨v,f,c,d,hd,hf,hc,h⟩ := JPaint.actual_linear
  obtain ⟨z,hz⟩ := JProgram.common hc
  have ho (n) : output v z d (f n) (halts n) :=
    ⟨hz _ (h n).1.1,(h n).2,(h n).1.2⟩
  have pair : Primrec (fun n => (graphId v (f n),z)) :=
    ((graphId_prim v).comp hf).pair (Primrec.const z)
  refine ⟨v,z,d,hd,⟨f,hf,pair,ho⟩,?_⟩
  intro p hp
  obtain ⟨g,hg,he⟩ := fixedInput_manyOne hp
  exact ⟨f ∘ g,hf.to_comp.comp hg,pair.to_comp.comp hg,fun n =>
    (propext (he n)).symm ▸ ho (g n)⟩
#print axioms linear
end JFixedProgram
