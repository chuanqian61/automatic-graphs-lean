import FCWild
import FCUniversalProfile

namespace FCFiberReduction
open Machines SerializedReductions FCGirth FCComponents FCAmbient
open FCKey FCComplete A07Standard FCUniversal FCWordDFA
set_option maxHeartbeats 2000000

theorem fibers_wild (r : ℕ) (hr : 2 ≤ r) :
    ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage) (B : List Bool → List Bool → Prop),
      Primrec index ∧ Function.Injective index ∧
      (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
      (∀ e, Profile r e (im e)) ∧
      (∀ e, FCFIN.FIN e ↔ NatCodec.natFC (index e)) ∧
      (∀ e, (im e).edges = (im 0).edges) ∧
      (∀ e x y, acc (SerializedReductions.edge (im e)) (zipPad x y) ↔ B x y) ∧
      (∀ x, ¬ B x x) ∧ (∀ x y, B x y → B y x) ∧
      (∀ x, {y | ∃ k, Nonempty (Walk B k x y)}.Finite) ∧
      Safe B (2*r+1) ∧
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
    FCWild.ambient_odd r hr' t g M 0,
    fun e _ _ _ hw => whole_component (D 0) (FCGuard.code g e) hw,hd⟩

#print axioms fibers_wild
end FCFiberReduction

namespace FCRealize
open Nat.Partrec (Code)
open A07Standard Encodable Denumerable FCStage FCComplete FCFiberReduction
open Machines SerializedReductions FCGirth

theorem realize_wild (k : ℕ) (hk : 2 ≤ k) :
    ∃ (g : GraphImage) (B : List Bool → List Bool → Prop),
      (∀ x y, acc (edge g) (zipPad x y) ↔ B x y) ∧
      (∀ x, ¬ B x x) ∧ (∀ x y, B x y → B y x) ∧
      (∀ x, {y | ∃ t, Nonempty (Walk B t x y)}.Finite) ∧
      Safe B (2*k+1) ∧
      ∀ r : ℕ × ℕ → ℕ, Computable r →
      ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage),
        Primrec index ∧ Function.Injective index ∧
        (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
        (∀ e, (im e).edges = g.edges) ∧
        (∀ e t x y, Walk B t x y →
          (acc (vertex (im e)) x ↔ acc (vertex (im e)) y)) ∧
        (∀ e f t x y, acc (vertex (im e)) x →
          acc (vertex (im f)) y → Walk B t x y → e = f) ∧
        (∀ e, Safe (FCUniversalLift.Adj (im e)) (2*k+1)) ∧
        (∀ e, HasClique (FCUniversalLift.Adj (im e)) 2 ∧
          ∀ n, HasClique (FCUniversalLift.Adj (im e)) n → n ≤ 2) ∧
        (∀ e q, Proper (im e) q ↔ ∀ s, r (e,s)+2 ≤ q) := by
  obtain ⟨u,v,B,hu,iu,pu,pr,_,edgeEq,eb,ir,sym,fin,allOdd,sat,dis⟩ := fibers_wild k hk
  refine ⟨v 0,B,eb 0,ir,sym,fin,allOdd,?_⟩
  intro r hr
  obtain ⟨f,hf,if',ef⟩ := ranged r hr
  exact ⟨u ∘ f,v ∘ f,hu.comp hf,iu.comp if',fun e => pu (f e),fun e => edgeEq (f e),
    fun e => sat (f e),fun e i t x y hx hy h => if' (dis _ _ t x y hx hy h),
    fun e => (pr (f e)).odd,fun e => (pr (f e)).clique,
    fun e => profile ef e (pr (f e))⟩

#print axioms realize_wild
end FCRealize

namespace FCNormalForm
open Machines SerializedReductions FCGirth FCComplete

theorem normalize_wild (k : ℕ) (hk : 2 ≤ k) :
    ∃ (g : GraphImage) (B : List Bool → List Bool → Prop),
      (∀ x y, acc (edge g) (zipPad x y) ↔ B x y) ∧
      (∀ x, ¬ B x x) ∧ (∀ x y, B x y → B y x) ∧
      (∀ x, {y | ∃ t, Nonempty (Walk B t x y)}.Finite) ∧
      Safe B (2*k+1) ∧
      ∀ (f : ℕ → ℕ) (source : ℕ → GraphImage), Computable f →
        (∀ e, NatCodec.interpretGraph (f e) = some (source e)) →
      ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage),
        Primrec index ∧ Function.Injective index ∧
        (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
        (∀ e, (im e).edges = g.edges) ∧
        (∀ e t x y, Walk B t x y →
          (acc (vertex (im e)) x ↔ acc (vertex (im e)) y)) ∧
        (∀ e i t x y, acc (vertex (im e)) x →
          acc (vertex (im i)) y → Walk B t x y → e = i) ∧
        (∀ e, Safe (FCUniversalLift.Adj (im e)) (2*k+1)) ∧
        (∀ e, HasClique (FCUniversalLift.Adj (im e)) 2 ∧
          ∀ n, HasClique (FCUniversalLift.Adj (im e)) n → n ≤ 2) ∧
        (∀ e q, Proper (im e) q ↔ 2 ≤ q ∧ Proper (source e) q) := by
  obtain ⟨g,B,h,ir,sy,fin,allOdd,hh⟩ := FCRealize.realize_wild k hk
  refine ⟨g,B,h,ir,sy,fin,allOdd,?_⟩
  intro f source hf hv
  obtain ⟨i,im,pr,inj,parse,eq,sat,dis,odd,cl,th⟩ := hh (lower f) (lower_comp hf)
  exact ⟨i,im,pr,inj,parse,eq,sat,dis,odd,cl,fun e q => (th e q).trans (lower_exact hv e q).symm⟩

#print axioms normalize_wild
end FCNormalForm

namespace FCUniversalProfile
open Machines SerializedReductions FCGirth FCComplete FCNormalForm

theorem universal_wild (k : ℕ) (hk : 2 ≤ k) :
    ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage) (B : List Bool → List Bool → Prop),
      Primrec index ∧ Function.Injective index ∧
      (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
      (∀ e, (im e).edges = (im 0).edges) ∧
      (∀ e x y, acc (edge (im e)) (zipPad x y) ↔ B x y) ∧
      (∀ x, ¬ B x x) ∧ (∀ x y, B x y → B y x) ∧
      (∀ x, {y | ∃ t, Nonempty (Walk B t x y)}.Finite) ∧
      Safe B (2*k+1) ∧
      (∀ e t x y, Walk B t x y →
        (acc (vertex (im e)) x ↔ acc (vertex (im e)) y)) ∧
      (∀ e i t x y, acc (vertex (im e)) x →
        acc (vertex (im i)) y → Walk B t x y → e = i) ∧
      (∀ e, Safe (FCUniversalLift.Adj (im e)) (2*k+1)) ∧
      (∀ e, HasClique (FCUniversalLift.Adj (im e)) 2 ∧
        ∀ n, HasClique (FCUniversalLift.Adj (im e)) n → n ≤ 2) ∧
      (∀ e q, Proper (im e) q ↔ 2 ≤ q ∧ AtMost e q) := by
  obtain ⟨g,B,h,ir,sy,fin,allOdd,hh⟩ := FCRealize.realize_wild k hk
  obtain ⟨i,im,pr,inj,parse,eq,sat,dis,odd,cl,th⟩ := hh (lower id) (lower_comp Computable.id)
  refine ⟨i,im,B,pr,inj,parse,fun e => (eq e).trans (eq 0).symm,?_,ir,sy,fin,allOdd,
    sat,dis,odd,cl,fun e q => (th e q).trans (lower_code e q).symm⟩
  intro e x y
  unfold edge
  rw [eq e]
  exact h x y

#print axioms universal_wild
end FCUniversalProfile
