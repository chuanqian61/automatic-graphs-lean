import ExactPalette
import FCShift

namespace FCShift
open AutoGraphs

variable {V : Type} {E : V → V → Prop} {k : ℕ}

/-- On repeated equal slots, eventually the common palette size is attained exactly.
No arbitrary product-multiplicativity principle is used. -/
theorem saturate (ir : ∀ x, ¬ E x x) (C : Circuit E k) (n : ℕ) :
    ∃ M : ℕ, ∀ m > M, ∀ q : ℕ,
      Nonempty (Coloring (mixedPalette (@ProdEdge m V E) (fun _ : Fin m => n)) q) ↔ n ≤ q := by
  classical
  obtain ⟨M,hM⟩ := amplify ir C (Fin (n-1))
  refine ⟨M, ?_⟩
  intro m hm q
  rw [mixedPaletteColorable _ _ (⟨0,by omega⟩ : Fin m) (by intro i; exact Nat.le_refl _) q]
  refine ⟨?_,Or.inl⟩
  rintro (h|g)
  · exact h
  · obtain ⟨c⟩ := g
    by_contra h
    have hq : q ≤ n-1 := by omega
    obtain ⟨x,y,he,hxy⟩ := hM m hm (fun v => Fin.castLE hq (c.val v))
    apply c.property he
    exact Fin.ext (congrArg (fun z : Fin (n-1) => z.val) hxy)

end FCShift
#print axioms FCShift.saturate
