import FCFiberReduction

namespace FCOneOne
open Nat.Partrec (Code)
open A07Standard Encodable Denumerable FCFIN
open FCFiberReduction

/-- Upgrade the FIN hardness proof to a primitive-recursive one-one reduction.
   Even if the search predicate is merely computable, its program code is
   fixed and the compiler only writes the literal via curry. -/
theorem fin {p : ℕ → Prop} (hp : SigmaTwo p) :
    ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧ ∀ n, p n ↔ FIN (f n) := by
  obtain ⟨r,hr,hchar⟩ := hp
  have hc := (output_comp hr).partrec
  have hp2 : Partrec (fun n : Nat => Part.some (output r n.unpair.1 n.unpair.2)) :=
    hc.comp (Primrec.unpair.to_comp)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp2)
  let f (e : Nat) := encode (Code.curry c e)
  refine ⟨f,Primrec.encode.comp (Code.curry_prim.comp (Primrec.const c) Primrec.id),
    fun _ _ h => (Code.curry_inj (Encodable.encode_injective h)).2,?_⟩
  intro e
  rw [hchar e,← output_bounded]
  have eq (s : Nat) : Code.eval (ofNat Code (f e)) s = Part.some (output r e s) := by
    simp [f,Code.eval_curry,hc]
  constructor
  · rintro ⟨K,hK⟩
    exact ⟨K,fun x ⟨s,hs⟩ => (by rw [eq,Part.mem_some_iff] at hs; simpa [hs] using hK s)⟩
  · rintro ⟨K,hK⟩
    exact ⟨K,fun s => hK _ ⟨s,by rw [eq]; simp⟩⟩

theorem complete :
    SigmaTwo NatCodec.natFC ∧
    ∀ p : ℕ → Prop, SigmaTwo p →
      ∃ f : ℕ → ℕ, Primrec f ∧ Function.Injective f ∧ ∀ n, p n ↔ NatCodec.natFC (f n) := by
  refine ⟨FCComplete.sigmaTwoComplete.1,?_⟩
  obtain ⟨g,_,_,hg,ig,_,_,eg,_⟩ := fibers 2 (le_refl _)
  intro p hp
  obtain ⟨f,hf,if',ef⟩ := fin hp
  exact ⟨g ∘ f,hg.comp hf,ig.comp if',fun n => (ef n).trans (eg (f n))⟩

#print axioms fin
#print axioms complete
end FCOneOne
