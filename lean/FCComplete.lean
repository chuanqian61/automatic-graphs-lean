import FCUniversal
import FCUniversalLift
import PrimFiniteColorFinal

namespace FCComplete
open A07Standard FCKey FCSwitch FCStage FCUniversal FCUniversalLift FCGirth AutoGraphs
open Machines SerializedReductions
set_option maxHeartbeats 1000000

/-- The *decoded binary graph*, with no annotation or promise about the input. -/
def Proper (g : GraphImage) (q : ℕ) :=
  ∃ c : List Bool → Fin q, properColor (SerializedReductions.vertex g) (edge g) c

structure Profile (r e : ℕ) (g : GraphImage) : Prop where
  equalLength : ∀ x y, acc (edge g) (zipPad x y) → x.length = y.length
  symm : ∀ x y, Adj g x y → Adj g y x
  irreflexive : ∀ x, ¬ Adj g x x
  odd : Safe (Adj g) (2*r+1)
  clique : HasClique (Adj g) 2 ∧ ∀ k, HasClique (Adj g) k → k ≤ 2
  finite : ∀ [Fintype (outputs e)] (q : ℕ), Proper g q ↔ max 2 (Fintype.card (outputs e)) ≤ q
  infinite : (outputs e).Infinite → ∀ q, ¬ Proper g q

theorem symmetry (M : Library) (x y : FCDisplay.Point M) (h : Full M x y) :
    Full M y x := by
  cases h with
  | slot l a b he =>
    apply FCExact.Edge.slot
    refine ⟨⟨?_,?_⟩,fun j => Ne.symm (he.2 j)⟩
    · intro j
      exact (he.1.1 j).imp Eq.symm (FCSwitch.symm (M.switch _) _ _)
    · have hs : FCLayer.changed b.1 a.1 = FCLayer.changed a.1 b.1 := by
        ext j
        simp only [FCLayer.changed, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_comm
      rw [hs]
      exact he.1.2

variable {A Q G : Type} (D : Setup A Q G)
noncomputable def represented :=
  FCBinary.image (FCWordDFA.letters (atlas D)) (FCUniversal.family D) (relation D) (param D)

theorem instance_exact {r e : ℕ} (hr : 2 ≤ r) (ht : Threshold (L D) (outputs e))
    (hs : Seed (L D)) (hp : ∀ i, Nonempty (Prelude ((L D).switch i) r)) :
    Profile r e (represented D) ∧ (NatCodec.natFC (number D (param D)) ↔ FCFIN.FIN e) := by
  letI := (FCWordDFA.dom (atlas D) eligible).tab.eq
  let P := FCTapeAdapter.presentation (input D) (init D)
  let T := FCDisplay.tapeTrack (input D) (init D) marks (fun _ => rfl)
  have H : Spec eligible P T (FCWordDFA.letters (atlas D))
      (FCUniversal.family D) (relation D) (param D) :=
    ⟨FCUniversal.vertex D,FCUniversal.pair D⟩
  let pl : ∀ i, Prelude ((L D).switch i) r := fun i => Classical.choice (hp i)
  have hG : Safe (Adj (represented D)) (2*r+1) := girth H (isolatedGirth _ pl)
  have hC := FCSwitch.clique (L D) pl hr hs
  refine ⟨⟨fun x y h => FCUniversalLift.length (a:=FCWordDFA.letters (atlas D))
    (f:=FCUniversal.family D) (d:=relation D) (p:=param D) x y h,
    fun x y h => (reflect H _ _).mp (symmetry (L D) _ _ ((reflect H x y).mpr h)),?_,hG,
    ⟨(FCUniversalLift.clique H _).mpr hC.1,
      fun k hk => hC.2 k ((FCUniversalLift.clique H _).mp hk)⟩,?_,?_⟩,
    (FCUniversalLift.natFC H).trans ((finIff _ _ ht hs).trans (finite_iff e))⟩
  · intro x h
    have := hG 1 x (.step (.nil x) h) rfl
    omega
  · intro hF q
    cases q with
    | zero =>
      constructor
      · rintro ⟨c,_⟩; exact Fin.elim0 (c [])
      · intro h; omega
    | succ q =>
      exact (chromatic H _ (Nat.succ_pos q)).trans (finiteExact _ _ ht hs _)
  · intro hi q
    cases q with
    | zero => rintro ⟨c,_⟩; exact Fin.elim0 (c [])
    | succ q =>
      exact fun h => infiniteExact _ _ ht hs hi _ ((chromatic H _ (Nat.succ_pos q)).mp h)

/-- Even the entire binary edge table is independent of e. -/
theorem reduction (r : ℕ) (hr : 2 ≤ r) :
    ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage),
      Primrec index ∧ (∀ e, (im e).edges = (im 0).edges) ∧
      (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
      (∀ e, Profile r e (im e)) ∧ (∀ e, FCFIN.FIN e ↔ NatCodec.natFC (index e)) := by
  obtain ⟨T,t,g,M,hM⟩ := FCKey.sourced
  have hr' : 0 < r := by omega
  let D := fun e => make r t g M e hr'
  let index := fun e => number (D 0) (FCGuard.code g e)
  have h (e : ℕ) :
      Profile r e (represented (D e)) ∧ (NatCodec.natFC (index e) ↔ FCFIN.FIN e) := by
    obtain ⟨ht,hs,hp,_⟩ := hM r hr' e
    exact instance_exact (D e) hr ht hs hp
  exact ⟨index,fun e => represented (D e),(primitive (D 0)).comp (FCGuard.code_prim g),
    fun _ => rfl,fun e => FCBinary.parse (FCWordDFA.letters (atlas (D 0)))
      (FCUniversal.family (D 0)) (relation (D 0)) (FCGuard.code g e),
    fun e => (h e).1,fun e => (h e).2.symm⟩

theorem fin_reduces : Reduces FCFIN.FIN NatCodec.natFC := by
  obtain ⟨f,_,hf,_,_,_,h⟩ := reduction 2 (le_refl _)
  exact ⟨f,hf.to_comp,h⟩

theorem sigmaTwoComplete : SigmaTwo NatCodec.natFC ∧
    ∀ p, SigmaTwo p → Reduces p NatCodec.natFC :=
  ⟨PrimFiniteColor.fc_sigmaTwo,fun _ h => (FCFIN.fin_hard h).compose fin_reduces⟩
end FCComplete
#print axioms FCComplete.reduction
#print axioms FCComplete.sigmaTwoComplete
