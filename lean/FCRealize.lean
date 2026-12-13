import FCFiberReduction

namespace FCRealize
open Nat.Partrec (Code)
open A07Standard Encodable Denumerable FCStage FCComplete FCFiberReduction
open Machines SerializedReductions FCGirth

/-- The range of the program for e is the initial segment of possibly
   infinite size sup_s (r(e,s)+2). No monotonicity or modulus is required. -/
theorem ranged (r : ℕ × ℕ → ℕ) (hr : Computable r) :
    ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧
      ∀ e x, x ∈ outputs (f e) ↔ ∃ s, x < r (e,s)+2 := by
  let a := fun p : ℕ × ℕ => min p.2.unpair.2 (r (p.1,p.2.unpair.1)+1)
  have ha : Computable a := by
    have hu := Primrec.unpair.to_comp.comp (Computable.snd (α:=ℕ))
    exact Primrec.nat_min.to_comp.comp (Computable.snd.comp hu)
      (Primrec.succ.to_comp.comp (hr.comp (Computable.fst.pair (Computable.fst.comp hu))))
  have hp2 : Partrec (fun n : Nat => Part.some (a n.unpair)) :=
    ha.partrec.comp Primrec.unpair.to_comp
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp2)
  let f (e : Nat) := encode (Code.curry c e)
  refine ⟨f,Primrec.encode.comp (Code.curry_prim.comp (Primrec.const c) Primrec.id),
    fun _ _ h => (Code.curry_inj (Encodable.encode_injective h)).2,?_⟩
  intro e x
  have eq (s : Nat) : Code.eval (ofNat Code (f e)) s = Part.some (a (e,s)) := by
    simp [f,Code.eval_curry,hc]
  constructor
  · rintro ⟨n,hn⟩
    rw [eq,Part.mem_some_iff] at hn
    refine ⟨n.unpair.1,?_⟩
    simp only [a] at hn
    omega
  · rintro ⟨s,hx⟩
    refine ⟨Nat.pair s x,?_⟩
    rw [eq,Part.mem_some_iff]
    simp only [a,Nat.unpair_pair]
    omega

theorem profile {r : ℕ × ℕ → ℕ} {f : ℕ → ℕ}
    (h : ∀ e x, x ∈ outputs (f e) ↔ ∃ s, x < r (e,s)+2)
    {k : ℕ} {g : GraphImage} (e : ℕ) (hp : Profile k (f e) g) (q : ℕ) :
    Proper g q ↔ ∀ s, r (e,s)+2 ≤ q := by
  classical
  constructor
  · intro hq s
    have hfin : (outputs (f e)).Finite := by
      by_contra hh
      exact hp.infinite hh q hq
    letI := hfin.fintype
    let j : Fin (r (e,s)+2) → outputs (f e) := fun i => ⟨i.val,(h _ _).mpr ⟨s,i.isLt⟩⟩
    have hi : Function.Injective j := by
      intro a b he
      exact Fin.ext (congrArg (fun x : outputs (f e) => x.val) he)
    have hc := Fintype.card_le_of_injective j hi
    rw [Fintype.card_fin] at hc
    exact hc.trans ((le_max_right ..).trans ((hp.finite q).mp hq))
  · intro hq
    have b (x : outputs (f e)) : x.val < q := by
      obtain ⟨s,hs⟩ := (h _ _).mp x.property
      exact lt_of_lt_of_le hs (hq s)
    let j : outputs (f e) → Fin q := fun x => ⟨x.val,b x⟩
    have hi : Function.Injective j := by
      intro a b he
      exact Subtype.ext (congrArg (fun x : Fin q => x.val) he)
    letI : Finite (outputs (f e)) := Finite.of_injective _ hi
    letI := Fintype.ofFinite (outputs (f e))
    have hc := Fintype.card_le_of_injective j hi
    rw [Fintype.card_fin] at hc
    exact (hp.finite q).mpr (max_le (by have := hq 0; omega) hc)

/-- A single ambient graph for every computable approximation, not just one per
    approximation. Its selected regular domains are saturated by components. -/
theorem realize (k : ℕ) (hk : 2 ≤ k) :
    ∃ (g : GraphImage) (B : List Bool → List Bool → Prop),
      (∀ x y, acc (edge g) (zipPad x y) ↔ B x y) ∧
      (∀ x, ¬ B x x) ∧ (∀ x y, B x y → B y x) ∧
      (∀ x, {y | ∃ t, Nonempty (Walk B t x y)}.Finite) ∧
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
  obtain ⟨u,v,B,hu,iu,pu,pr,_,edgeEq,eb,ir,sym,fin,sat,dis⟩ := fibers k hk
  refine ⟨v 0,B,eb 0,ir,sym,fin,?_⟩
  intro r hr
  obtain ⟨f,hf,if',ef⟩ := ranged r hr
  exact ⟨u ∘ f,v ∘ f,hu.comp hf,iu.comp if',fun e => pu (f e),fun e => edgeEq (f e),
    fun e => sat (f e),fun e i t x y hx hy h => if' (dis _ _ t x y hx hy h),
    fun e => (pr (f e)).odd,fun e => (pr (f e)).clique,
    fun e => profile ef e (pr (f e))⟩

#print axioms realize
end FCRealize
