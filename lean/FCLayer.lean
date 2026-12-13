import ExactPalette

namespace FCLayer
variable {m : ℕ} {V : Fin m → Type}
open Classical in
noncomputable def changed (x y : (i : Fin m) → V i) : Finset (Fin m) :=
  Finset.univ.filter fun i => x i ≠ y i

def ProdEdge (E : (i : Fin m) → V i → V i → Prop) (x y : (i : Fin m) → V i) : Prop :=
  (∀ i, x i = y i ∨ E i (x i) (y i)) ∧ (changed x y).card % 2 = 1

open Classical
theorem parity_sum (x y : (i : Fin m) → V i) (c : (i : Fin m) → V i → Fin 2)
    (good : ∀ i, x i ≠ y i → c i (x i) ≠ c i (y i)) (s : Finset (Fin m)) :
    ((s.filter (fun i => (c i (x i)).val = 1)).card + (s.filter (fun i => (c i (y i)).val = 1)).card) % 2 =
      (s.filter (fun i => x i ≠ y i)).card % 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s h ih =>
    have inc : ∀ P : Fin m → Prop, ∀ [DecidablePred P],
        ((insert i s).filter P).card = (s.filter P).card + if P i then 1 else 0 := by
      intro P d
      rw [Finset.filter_insert]
      by_cases hh : P i
      · rw [if_pos hh,if_pos hh,Finset.card_insert_of_not_mem (fun ht => h (Finset.mem_filter.mp ht).1)]
      · rw [if_neg hh,if_neg hh,Nat.add_zero]
    rw [inc,inc,inc]
    by_cases hxy : x i = y i
    · rw [if_neg (not_not_intro hxy), hxy]
      split <;> omega
    · rw [if_pos hxy]
      have hn := good i hxy
      split <;> split <;> omega

theorem bipartiteProduct (E : (i : Fin m) → V i → V i → Prop)
    (small : ∀ i, Nonempty (AutoGraphs.Coloring (E i) 2)) :
    Nonempty (AutoGraphs.Coloring (ProdEdge E) 2) := by
  classical
  let c := fun i => (Classical.choice (small i)).val
  refine ⟨⟨fun x => ⟨(Finset.univ.filter (fun i => (c i (x i)).val = 1)).card % 2,Nat.mod_lt _ (by decide)⟩,?_⟩⟩
  intro x y hxy he
  have hsum := parity_sum x y c (fun i hi =>
    (Classical.choice (small i)).property ((hxy.1 i).resolve_left hi)) Finset.univ
  have hc := hxy.2
  unfold changed at hc
  rw [hc] at hsum
  have hv := congrArg Fin.val he
  dsimp only at hv
  omega

theorem mixedUpper (E : (i : Fin m) → V i → V i → Prop)
    (ns : Fin m → ℕ) (K : ℕ)
    (good : ∀ i, K < ns i → Nonempty (AutoGraphs.Coloring (E i) 2)) :
    Nonempty (AutoGraphs.Coloring (AutoGraphs.mixedPalette (ProdEdge E) ns) (max 2 K)) := by
  by_cases he : ∃ i, ns i ≤ K
  · obtain ⟨i,hi⟩ := he
    refine ⟨⟨fun x => Fin.castLE (hi.trans (le_max_right 2 K)) (x.2 i), ?_⟩⟩
    intro x y hxy heq
    exact hxy.2 i (Fin.ext (congrArg (fun t : Fin (max 2 K) => t.val) heq))
  · push_neg at he
    obtain ⟨c⟩ := bipartiteProduct E (fun i => good i (he i))
    refine ⟨⟨fun x => Fin.castLE (le_max_left 2 K) (c.val x.1), ?_⟩⟩
    intro x y hxy heq
    exact c.property (show ProdEdge E x.1 y.1 from hxy.1) (Fin.ext (congrArg (fun t : Fin (max 2 K) => t.val) heq))

#print axioms mixedUpper
end FCLayer
