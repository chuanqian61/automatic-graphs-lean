import FCArcNumber
import FCNormalForm

namespace FCArc
open Machines SerializedReductions FCNormalize FCComplete FCNormalForm FCGirth
set_option maxHeartbeats 400000

/-- No isolated-edge repair is necessary if the input graph already requires at least three colors. -/
theorem arc_edge (p : Input) (hs : ScopeEnd.simpleOn (vertex (parse p)) (edge (parse p)))
    (hl : Equal (vertex (parse p)) (edge (parse p)))
    (hn : ¬ Proper (parse p) 2) :
    ∃ x y, FCUniversalLift.Adj (actual p) x y := by
  classical
  let v := vertex (parse p)
  let e := edge (parse p)
  let a := Machines.boolTable
  let out := fun x => ∃ z, acc (arc a v e) z ∧ fst z = x
  by_contra hh
  apply hn
  let c := fun x => if out x then (1 : Fin 2) else 0
  refine ⟨c,?_⟩
  have diff (x y) (h : Oriented a v e x y) : c x ≠ c y := by
    obtain ⟨z,hz,rfl,rfl⟩ := realize a v e hl x y h
    have hx : out (fst z) := ⟨z,hz,rfl⟩
    have hy : ¬ out (snd z) := by
      rintro ⟨w,hw,he⟩
      apply hh
      exact ⟨⟨bits a z,(actual_v ..).mpr ((vert ..).mpr ⟨z,hz,rfl⟩)⟩,
        ⟨bits a w,(actual_v ..).mpr ((vert ..).mpr ⟨w,hw,rfl⟩)⟩,
        (actual_e ..).mpr ((exactE ..).mpr (Or.inl he.symm))⟩
    simp [c,hx,hy]
  intro x y hx hy h
  exact (oriented a v e hs hl x y hx hy h).elim (diff x y) (fun e => (diff y x e).symm)

def ExactTwo (g : GraphImage) := HasClique (FCUniversalLift.Adj g) 2 ∧
    ∀ k, HasClique (FCUniversalLift.Adj g) k → k ≤ 2

theorem two {g : GraphImage} {m : ℕ} (hm : 3 < m) (h : Promise g m)
    (hw : ∃ x y, FCUniversalLift.Adj g x y) : ExactTwo g := by
  constructor
  · obtain ⟨x,y,hxy⟩ := hw
    have hyx : FCUniversalLift.Adj g y x := (h.simple.2 _ _ x.property y.property).mp hxy
    have hne : x ≠ y := by
      rintro rfl
      exact h.simple.1 _ x.property hxy
    let f := fun j : Fin 2 => if j.val = 0 then x else y
    refine ⟨f,?_,?_⟩
    · intro j k hjk
      unfold f at hjk
      split at hjk <;> split at hjk <;> first | omega | exact False.elim (hne hjk) | exact False.elim (hne hjk.symm)
    · intro j k hjk
      unfold f
      split <;> split <;> first | omega | exact hxy | exact hyx
  · rintro k ⟨f,_,hc⟩
    by_cases ht : k ≤ 2
    · exact ht
    exfalso
    let a : Fin k := ⟨0,by omega⟩
    let b : Fin k := ⟨1,by omega⟩
    let c : Fin k := ⟨2,by omega⟩
    exact Nat.not_le_of_lt hm (h.odd 3 (f a) (.step (.step (.step (.nil _) (hc a b (by simp [a,b])))
      (hc b c (by simp [b,c]))) (hc c a (by simp [c,a]))) rfl)

theorem sharp_lift {r i n : ℕ} {g : GraphImage} (h : Profile r i g)
    (d : NatCodec.interpretGraph n = some g) (hr : 2 ≤ r) (hn : ¬ Proper g 2) :
    Promise (actual (decoded n)) (2*r+1) ∧ ExactTwo (actual (decoded n)) := by
  have hs : ScopeEnd.simpleOn (vertex g) (edge g) :=
    ⟨fun x hx => h.irreflexive ⟨x,hx⟩,fun x y hx hy =>
     ⟨h.symm ⟨x,hx⟩ ⟨y,hy⟩,h.symm ⟨y,hy⟩ ⟨x,hx⟩⟩⟩
  have hl : Equal (vertex g) (edge g) := fun x y _ _ => h.equalLength x y
  have hp := (lift h d).2
  refine ⟨hp,two (by omega) hp (arc_edge (decoded n) ?_ ?_ ?_)⟩ <;> rw [decoded_exact _ _ d] <;> assumption

theorem opt_iff {n : ℕ} {g : GraphImage} (hg : NatCodec.interpretGraph n = some g) :
    NatCodec.natFC n ↔ ∃ q, 2 ≤ q ∧ Proper g q := by
  simp only [NatCodec.natFC,hg,Option.some.injEq,exists_eq_left']
  constructor
  · rintro ⟨k,c,h⟩
    refine ⟨k+2,by omega,fun x => (c x).castSucc,?_⟩
    intro x y hx hy he heq
    have hu := congrArg Fin.val heq
    exact h x y hx hy he (Fin.ext hu)
  · rintro ⟨q,hq,c,h⟩
    cases q with
    | zero => omega
    | succ k => exact ⟨k,c,h⟩

/-- Add one to the lower approximation of the input chromatic threshold.
The finite case has chromatic number at least 3, forcing an edge in its arc graph. -/
theorem sharp (r : ℕ) (hr : 2 ≤ r) :
    ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage),
      Primrec index ∧ (∀ e, (im e).edges = (im 0).edges) ∧
      (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
      (∀ e, Promise (im e) (2*r+1) ∧ ExactTwo (im e)) ∧
      (∀ e, FCFIN.FIN e ↔ NatCodec.natFC (index e)) := by
  obtain ⟨u,v,hu,_,hv,hp,hm⟩ := FCComplete.reduction r hr
  let inc := fun p => lower u p + 1
  have hi : Computable inc := Primrec.succ.to_comp.comp (lower_comp hu.to_comp)
  obtain ⟨f,hf,_,he⟩ := FCRealize.ranged inc hi
  have hb (i q : ℕ) := FCRealize.profile he i (hp (f i)) q
  have hn (i : ℕ) : ¬ Proper (v (f i)) 2 := by
    intro h
    have := (hb i 2).mp h 0
    unfold inc at this
    omega
  refine ⟨(fun e => number (u (f e))),fun e => actual (decoded (u (f e))),primitive.comp (hu.comp hf),
    fun e => fixed _ _,fun e => indexed (u (f e)),fun e => sharp_lift (hp _) (hv _) hr (hn e),?_⟩
  intro e
  rw [(lift (hp (f e)) (hv (f e))).1,hm e,opt_iff (hv e),opt_iff (hv (f e))]
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨q+1,by have := hq.1; omega,(hb e _).mpr ?_⟩
    intro t
    have := (lower_exact hv e q).mp hq t
    unfold inc
    omega
  · rintro ⟨q,_,hq⟩
    refine ⟨q,(lower_exact hv e q).mpr ?_⟩
    intro t
    have := (hb e q).mp hq t
    unfold inc at this
    omega

#print axioms sharp
end FCArc
