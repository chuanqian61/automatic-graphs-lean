import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Lean.Elab.Tactic.Omega

namespace AutoGraphs

abbrev Coloring (R : A → A → Prop) (q : Nat) :=
  { c : A → Fin q // ∀ ⦃x y⦄, R x y → c x ≠ c y }

def palette (R : A → A → Prop) (n : Nat) :
    (A × Fin n) → (A × Fin n) → Prop :=
  fun x y => R x.1 y.1 ∧ x.2 ≠ y.2

theorem repeated_color {n q : Nat} (h : q < n) (f : Fin n → Fin q) :
    ∃ i j, i ≠ j ∧ f i = f j := by
  classical
  by_contra! hno
  have hinj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact hno i j hn he
  have hc : n ≤ q := by
    simpa using Fintype.card_le_of_injective f hinj
  omega

theorem extractColor (R : A → A → Prop) {n q : Nat} (h : q < n)
    (g : Coloring (palette R n) q) : Nonempty (Coloring R q) := by
  classical
  have repWitness (x : A) := repeated_color h (fun i => g.val (x,i))
  let first (x : A) := Classical.choose (repWitness x)
  have at_first (x : A) : ∃ j, first x ≠ j ∧ g.val (x,first x) = g.val (x,j) :=
    Classical.choose_spec (repWitness x)
  refine ⟨⟨fun x => g.val (x,first x),?_⟩⟩
  intro x y hxy hval
  by_cases hidx : first x = first y
  · obtain ⟨j,hj,he⟩ := at_first y
    apply g.property (show palette R n (x,first x) (y,j) from ⟨hxy,hidx.symm ▸ hj⟩)
    exact hval.trans he
  · exact g.property (show palette R n (x,first x) (y,first y) from ⟨hxy,hidx⟩) hval

/-- Exact threshold form of chromatic truncation by a complete palette,
including the empty-vertex and zero-color cases. -/
theorem paletteColorable (R : A → A → Prop) (n q : Nat) :
    Nonempty (Coloring (palette R n) q) ↔ n ≤ q ∨ Nonempty (Coloring R q) := by
  constructor
  · rintro ⟨g⟩
    by_cases h : n ≤ q
    · exact Or.inl h
    · exact Or.inr (extractColor R (by omega) g)
  · intro hcase
    cases hcase with
    | inl h =>
      refine ⟨⟨fun x => Fin.castLE h x.2,?_⟩⟩
      intro x y he eq
      apply he.2
      apply Fin.ext
      exact congrArg (fun z : Fin q => z.val) eq
    | inr h =>
      obtain ⟨g⟩ := h
      refine ⟨⟨fun x => g.val x.1,?_⟩⟩
      intro x y he
      exact g.property (show R x.1 y.1 from he.1)


variable {I : Type}
def mixedPalette (R : A → A → Prop) (ns : I → Nat) :
    (A × ((i : I) → Fin (ns i))) → (A × ((i : I) → Fin (ns i))) → Prop :=
  fun x y => R x.1 y.1 ∧ ∀ i, x.2 i ≠ y.2 i

theorem mixedPaletteColorable (R : A → A → Prop) (ns : I → Nat)
    (i₀ : I) (small : ∀ i, ns i₀ ≤ ns i) (q : Nat) :
    Nonempty (Coloring (mixedPalette R ns) q) ↔
      ns i₀ ≤ q ∨ Nonempty (Coloring R q) := by
  constructor
  · rintro ⟨g⟩
    let embed : (A × Fin (ns i₀)) → (A × ((i : I) → Fin (ns i))) :=
      fun x => (x.1,fun i => Fin.castLE (small i) x.2)
    apply (paletteColorable R (ns i₀) q).mp
    refine ⟨⟨fun x => g.val (embed x),?_⟩⟩
    intro x y hxy
    apply g.property
    refine ⟨hxy.1,?_⟩
    intro i h
    apply hxy.2
    apply Fin.ext
    exact congrArg (fun z : Fin (ns i) => z.val) h
  · intro h
    cases h with
    | inl h =>
      refine ⟨⟨fun x => Fin.castLE h (x.2 i₀),?_⟩⟩
      intro x y he heq
      apply he.2 i₀
      apply Fin.ext
      exact congrArg (fun z : Fin q => z.val) heq
    | inr h =>
      obtain ⟨g⟩ := h
      refine ⟨⟨fun x => g.val x.1,?_⟩⟩
      intro x y he
      exact g.property (show R x.1 y.1 from he.1)

#print axioms paletteColorable
#print axioms mixedPaletteColorable
end AutoGraphs
