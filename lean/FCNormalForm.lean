import FCRealize

namespace FCNormalForm
open Machines SerializedReductions FCGirth FCComplete

def lower (f : ℕ → ℕ) (p : ℕ × ℕ) :=
  bif PrimFiniteColor.test (f p.1,p.2.unpair.1,p.2.unpair.2) then 0 else p.2.unpair.1

theorem lower_comp {f : ℕ → ℕ} (h : Computable f) : Computable (lower f) := by
  have h' := Primrec.unpair.to_comp.comp (Computable.snd (α:=ℕ))
  exact Computable.cond (PrimFiniteColor.test_prim.to_comp.comp ((h.comp Computable.fst).pair h'))
    (Computable.const 0) (Computable.fst.comp h')

theorem true_iff {c : ℕ} {g : GraphImage} (hc : NatCodec.interpretGraph c = some g)
    (k n : ℕ) : PrimFiniteColor.test (c,k,n) = true ↔
    ∃ a : List Bool → Fin (k+1), properOn (vertex g) (edge g) n a := by
  rw [PrimFiniteColor.test_correct,NatUpper.testFC,hc]
  exact localColorValid_correct ..

theorem lower_exact {f : ℕ → ℕ} {g : ℕ → GraphImage} (hv : ∀ e, NatCodec.interpretGraph (f e) = some (g e))
    (e q : ℕ) : 2 ≤ q ∧ Proper (g e) q ↔ ∀ t, lower f (e,t)+2 ≤ q := by
  constructor
  · rintro ⟨hq,c,hc⟩ t
    rw [lower]
    by_cases h : q ≤ t.unpair.1 + 1
    · have ht : PrimFiniteColor.test (f e,t.unpair.1,t.unpair.2) = true := by
        apply (true_iff (hv e) _ _).mpr
        refine ⟨fun x => Fin.castLE h (c x),?_⟩
        intro x y _ _ hx hy he heq
        have hv' := congrArg Fin.val heq
        exact hc x y hx hy he (Fin.ext hv')
      simp [ht,hq]
    · cases ha : PrimFiniteColor.test (f e,t.unpair.1,t.unpair.2) <;> simp [ha] <;> omega
  · intro h
    have hq : 2 ≤ q := by have := h 0; omega
    refine ⟨hq,?_⟩
    cases q with
    | zero => omega
    | succ k =>
      apply (finite_color_compact boolTable _ _ k).mp
      intro n
      apply (true_iff (hv e) _ _).mp
      have hh := h (Nat.pair k n)
      cases ht : PrimFiniteColor.test (f e,k,n)
      · simp only [lower,Nat.unpair_pair,ht,Bool.cond_false] at hh
        omega
      · rfl

/-- A fixed binary simple automatic relation reproduces every computable family
  of ordinary finite-coloring thresholds after applying the floor at two. -/
theorem normalize (k : ℕ) (hk : 2 ≤ k) :
    ∃ (g : GraphImage) (B : List Bool → List Bool → Prop),
      (∀ x y, acc (edge g) (zipPad x y) ↔ B x y) ∧
      (∀ x, ¬ B x x) ∧ (∀ x y, B x y → B y x) ∧
      (∀ x, {y | ∃ t, Nonempty (Walk B t x y)}.Finite) ∧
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
  obtain ⟨g,B,h,ir,sy,fin,hh⟩ := FCRealize.realize k hk
  refine ⟨g,B,h,ir,sy,fin,?_⟩
  intro f source hf hv
  obtain ⟨i,im,pr,inj,parse,eq,sat,dis,odd,cl,th⟩ := hh (lower f) (lower_comp hf)
  exact ⟨i,im,pr,inj,parse,eq,sat,dis,odd,cl,fun e q => (th e q).trans (lower_exact hv e q).symm⟩

#print axioms lower_exact
#print axioms normalize
end FCNormalForm
