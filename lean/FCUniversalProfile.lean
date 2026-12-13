import FCNormalForm

namespace FCUniversalProfile
open Machines SerializedReductions FCGirth FCComplete FCNormalForm

def AtMost (e q : ℕ) : Prop := ∃ g, NatCodec.interpretGraph e = some g ∧ Proper g q

theorem lower_code (e q : ℕ) : 2 ≤ q ∧ AtMost e q ↔ ∀ t, lower id (e,t)+2 ≤ q := by
  cases he : NatCodec.interpretGraph e with
  | none =>
    constructor
    · rintro ⟨_,g,hg,_⟩
      rw [he] at hg; contradiction
    · intro h
      have hh := h (Nat.pair q 0)
      have ht : PrimFiniteColor.test (e,q,0) = false := by
        cases hc : PrimFiniteColor.test (e,q,0) with
        | false => rfl
        | true =>
          have hw := (PrimFiniteColor.test_correct e q 0).mp hc
          simp [NatUpper.testFC,he] at hw
      simp only [lower,id_eq,Nat.unpair_pair,ht,Bool.cond_false] at hh
      omega
  | some g =>
    have h : AtMost e q ↔ Proper g q := by
      simp only [AtMost,he,Option.some.injEq,exists_eq_left']
    rw [h]
    exact lower_exact (f:=fun _ => e) (g:=fun _ => g) (fun _ => he) e q

/-- A single injection simultaneously re-encodes all input descriptions.
Malformed input accepts no finite threshold. -/
theorem universal (k : ℕ) (hk : 2 ≤ k) :
    ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage) (B : List Bool → List Bool → Prop),
      Primrec index ∧ Function.Injective index ∧
      (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
      (∀ e, (im e).edges = (im 0).edges) ∧
      (∀ e x y, acc (edge (im e)) (zipPad x y) ↔ B x y) ∧
      (∀ x, ¬ B x x) ∧ (∀ x y, B x y → B y x) ∧
      (∀ x, {y | ∃ t, Nonempty (Walk B t x y)}.Finite) ∧
      (∀ e t x y, Walk B t x y →
        (acc (vertex (im e)) x ↔ acc (vertex (im e)) y)) ∧
      (∀ e i t x y, acc (vertex (im e)) x →
        acc (vertex (im i)) y → Walk B t x y → e = i) ∧
      (∀ e, Safe (FCUniversalLift.Adj (im e)) (2*k+1)) ∧
      (∀ e, HasClique (FCUniversalLift.Adj (im e)) 2 ∧
        ∀ n, HasClique (FCUniversalLift.Adj (im e)) n → n ≤ 2) ∧
      (∀ e q, Proper (im e) q ↔ 2 ≤ q ∧ AtMost e q) := by
  obtain ⟨g,B,h,ir,sy,fin,hh⟩ := FCRealize.realize k hk
  obtain ⟨i,im,pr,inj,parse,eq,sat,dis,odd,cl,th⟩ := hh (lower id) (lower_comp Computable.id)
  refine ⟨i,im,B,pr,inj,parse,fun e => (eq e).trans (eq 0).symm,?_,ir,sy,fin,
    sat,dis,odd,cl,fun e q => (th e q).trans (lower_code e q).symm⟩
  intro e x y
  unfold edge
  rw [eq e]
  exact h x y

#print axioms universal
end FCUniversalProfile
