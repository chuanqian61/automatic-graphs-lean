import FCPaintIndex
import JCat
import StrongC2

namespace JProgram
open Machines SerializedReductions FCPaintIndex FCComplete WireC2 JRealized
open A07Standard NatCodec PrimWire
set_option maxHeartbeats 600000

/-- One fixed ordinary painting program, irrespective of the varying edge map. -/
theorem common {c : List Bool → Fin 2} (hc : Primrec (fun w => (c w).val)) :
    ∃ z : ℕ, ∀ i, promise i c → ∃ g, interpretGraph i = some g ∧
      WirePromise.simple (vertex g) (edge g) ∧ Supplied g 2 z := by
  obtain ⟨z,ht,he⟩ := code_of_prim c hc
  refine ⟨z,?_⟩
  rintro i ⟨g,hg,hs,hp⟩
  exact ⟨g,hg,hs,ht,c,hp,he⟩

theorem regular_supplied :
    ∃ (v : DFA Bool) (f : ℕ → Flat) (z : ℕ), Primrec f ∧
      Primrec (fun n => (graphId v (f n),z)) ∧ ∀ n,
      (∃ g, interpretGraph (graphId v (f n)) = some g ∧
         WirePromise.simple (vertex g) (edge g) ∧ Supplied g 2 z) ∧
      StrongC2.fixedRS (f n) ∧ (halts n → StrongC2.two v (f n)) ∧
      (halts n ↔ natRC (graphId v (f n))) ∧ (halts n ↔ natRS (sepId (f n))) := by
  obtain ⟨v,f,c,hf,hc,h⟩ := StrongC2.simultaneous
  obtain ⟨z,hz⟩ := common hc
  exact ⟨v,f,z,hf,((graphId_prim v).comp hf).pair (Primrec.const z),
    fun n => ⟨hz _ (h n).1,(h n).2⟩⟩

theorem linear_supplied :
    ∃ (v : DFA Bool) (f : ℕ → Flat) (z : ℕ → ℕ) (d : ℕ), 0 < d ∧ Primrec f ∧
      Primrec (fun n => (graphId v (f n),z n)) ∧ ∀ n,
      (∃ g, interpretGraph (graphId v (f n)) = some g ∧
         WirePromise.simple (vertex g) (edge g) ∧ Supplied g 2 (z n)) ∧
      parsedBound (graphId v (f n)) d (halts n) ∧
      (halts n ↔ natRC (graphId v (f n))) ∧ (halts n ↔ natRS (sepId (f n))) := by
  obtain ⟨v,f,c,d,hd,hf,h⟩ := linear_hard
  obtain ⟨z,hz,_,hw⟩ := compiler 1
  have hi := (graphId_prim v).comp hf
  refine ⟨v,f,fun n => z (graphId v (f n)),d,hd,hf,hi.pair (hz.comp hi),?_⟩
  intro n
  obtain ⟨g,hg,hs,hp⟩ := (h n).1
  have hl : Layered g := fun x y hx hy he => (hs.2 x y hx hy he).1
  exact ⟨⟨g,hg,hs,hw _ g hg hl ⟨c,hp⟩⟩,(h n).2⟩

#print axioms regular_supplied
#print axioms linear_supplied
end JProgram
