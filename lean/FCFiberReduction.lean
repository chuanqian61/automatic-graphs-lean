import FCComponents
import FCComplete

namespace FCFiberReduction
open Machines SerializedReductions FCGirth FCComponents FCAmbient
open FCKey FCComplete A07Standard FCUniversal FCWordDFA
set_option maxHeartbeats 2000000

/-- The parameter changes only the regular domain.  No distinct indices
    share even one ambient connected component. -/
theorem fibers (r : ℕ) (hr : 2 ≤ r) :
    ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage) (B : List Bool → List Bool → Prop),
      Primrec index ∧ Function.Injective index ∧
      (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
      (∀ e, Profile r e (im e)) ∧
      (∀ e, FCFIN.FIN e ↔ NatCodec.natFC (index e)) ∧
      (∀ e, (im e).edges = (im 0).edges) ∧
      (∀ e x y, acc (SerializedReductions.edge (im e)) (zipPad x y) ↔ B x y) ∧
      (∀ x, ¬ B x x) ∧ (∀ x y, B x y → B y x) ∧
      (∀ x, {y | ∃ k, Nonempty (Walk B k x y)}.Finite) ∧
      (∀ e k x y, Walk B k x y →
        (acc (SerializedReductions.vertex (im e)) x ↔ acc (SerializedReductions.vertex (im e)) y)) ∧
      (∀ e f k x y, acc (SerializedReductions.vertex (im e)) x →
        acc (SerializedReductions.vertex (im f)) y → Walk B k x y → e = f) := by
  obtain ⟨T,t,g,M,hM⟩ := FCKey.sourced
  have hr' : 0 < r := by omega
  let D := fun e => make r t g M e hr'
  let im := fun e => represented (D e)
  let index := fun e => number (D 0) (FCGuard.code g e)
  let B := ambient (D 0)
  have hp (e : ℕ) : NatCodec.interpretGraph (index e) = some (im e) :=
    FCBinary.parse (letters (atlas (D 0))) (family (D 0)) (relation (D 0)) (FCGuard.code g e)
  have hi (e : ℕ) : Profile r e (im e) ∧ (NatCodec.natFC (index e) ↔ FCFIN.FIN e) := by
    obtain ⟨ht,hs,hpre,_⟩ := hM r hr' e
    exact instance_exact (D e) hr ht hs hpre
  have hd (e f k : ℕ) (x y : List Bool) (hx : acc (SerializedReductions.vertex (im e)) x)
      (hy : acc (SerializedReductions.vertex (im f)) y) (hw : Walk B k x y) : e = f :=
    distinct_indices (D 0) (e:=e) (f:=f) hx hy hw
  have hinj : Function.Injective index := by
    intro e f h
    obtain ⟨x,_,_⟩ := (hi e).1.clique.1
    have he : im e = im f := Option.some.inj ((hp e).symm.trans ((congrArg NatCodec.interpretGraph h).trans (hp f)))
    have hv := (x 0).property
    exact hd e f 0 (x 0).val (x 0).val hv (by rw [←he]; exact hv) (.nil _)
  exact ⟨index,im,B,(primitive (D 0)).comp (FCGuard.code_prim g),hinj,hp,fun e => (hi e).1,
    fun e => (hi e).2.symm,fun _ => rfl,
    fun e => FCAmbient.common (D 0) (D e).s (FCGuard.code g e),
    (simple (D 0)).1,(simple (D 0)).2,finite_component (D 0),
    fun e _ _ _ hw => whole_component (D 0) (FCGuard.code g e) hw,hd⟩

#print axioms fibers
end FCFiberReduction
