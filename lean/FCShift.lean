import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi

/-!
An explicit witness for odd-product amplification. No high-girth theorem.
The product's changing set is defined by actual inequality, not by a supplied token.
Theorem 'amplify' excludes a fixed finite number of colours for ALL powers at once.
-/
namespace FCShift

variable {N k : ℕ} {A V : Type}

/-- Proper colouring on increasing (k+1)-tuples; values elsewhere do not matter. -/
def ShiftOK (N k : ℕ) (c : List (Fin N) → A) : Prop :=
  ∀ (a : Fin N) (u : List (Fin N)) (b : Fin N), u.length = k →
    (a :: (u ++ [b])).Pairwise (· < ·) → c (a :: u) ≠ c (u ++ [b])

/-- At most k iterated powersets suffice to bound the alphabet of a shift colouring. -/
theorem shiftBound (k : ℕ) (A : Type) [Fintype A] :
    ∃ M : ℕ, ∀ (N : ℕ) (c : List (Fin N) → A), ShiftOK N k c → N ≤ M := by
  classical
  induction k generalizing A with
  | zero =>
    refine ⟨Fintype.card A, ?_⟩
    intro N c hc
    have hi : Function.Injective (fun x : Fin N => c [x]) := by
      intro a b he
      by_contra h
      rcases Fin.lt_or_lt_of_ne h with hl|hl
      · exact hc a [] b rfl (by simp [hl]) he
      · exact hc b [] a rfl (by simp [hl]) he.symm
    simpa using Fintype.card_le_of_injective _ hi
  | succ k ih =>
    obtain ⟨M,hM⟩ := ih (A → Bool)
    refine ⟨M, ?_⟩
    intro N c hc
    let d : List (Fin N) → A → Bool := fun xs z =>
      decide (∃ t : Fin N, (xs ++ [t]).Pairwise (· < ·) ∧ c (xs ++ [t]) = z)
    apply hM N d
    intro a u b hk hp he
    let z := c ((a :: u) ++ [b])
    have hleft : d (a :: u) z = true := by
      apply decide_eq_true
      exact ⟨b, hp, rfl⟩
    rw [he] at hleft
    obtain ⟨t,ht,heq⟩ := of_decide_eq_true hleft
    have hab : a < b := (List.pairwise_cons.mp hp).1 b (by simp)
    have hbt : b < t :=
      (List.pairwise_append.mp ht).2.2 b (by simp) t (by simp)
    have hh : (a :: ((u ++ [b]) ++ [t])).Pairwise (· < ·) := by
      refine List.pairwise_cons.mpr ⟨?_,ht⟩
      intro x hx
      rcases List.mem_append.mp hx with h|h
      · exact (List.pairwise_cons.mp hp).1 x h
      · have hx' : x = t := by simpa using h
        exact hx'.symm ▸ lt_trans hab hbt
    exact hc a (u ++ [b]) t (by simp [hk]) hh heq.symm

/-- The k+2 vertices are read in descending order, including the wrap edge. -/
structure Circuit (E : V → V → Prop) (k : ℕ) where
  v : ℕ → V
  step : ∀ i ≤ k, E (v (i+1)) (v i)
  wrap : E (v 0) (v (k+1))
  odd : (k+2) % 2 = 1

open Classical in
noncomputable def changed (x y : Fin N → V) : Finset (Fin N) :=
  Finset.univ.filter fun i => x i ≠ y i

def ProdEdge (E : V → V → Prop) (x y : Fin N → V) : Prop :=
  (∀ i, x i = y i ∨ E (x i) (y i)) ∧ (changed x y).card % 2 = 1

def code (v : ℕ → V) (xs : List (Fin N)) (i : Fin N) : V :=
  if i ∈ xs then v (xs.idxOf i + 1) else v 0

variable {E : V → V → Prop}

theorem shiftEdge (ir : ∀ x, ¬ E x x) (C : Circuit E k)
    (a : Fin N) (u : List (Fin N)) (b : Fin N) (hk : u.length = k)
    (hp : (a :: (u ++ [b])).Nodup) :
    ProdEdge E (code C.v (a :: u)) (code C.v (u ++ [b])) := by
  classical
  let X := code C.v (a :: u)
  let Y := code C.v (u ++ [b])
  have ha := (List.nodup_cons.mp hp).1
  have hb : b ∉ u := by
    intro h
    exact (List.nodup_append.mp (List.nodup_cons.mp hp).2).2.2 h (by simp)
  have hab : a ≠ b := by
    intro h
    exact ha (by simp [h])
  have hE : ∀ i ∈ (a :: (u ++ [b])), E (X i) (Y i) := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | hi
    · simpa [X, Y, code, ha] using C.step 0 (Nat.zero_le k)
    have hai : a ≠ i := by
      intro h
      exact ha (h.symm ▸ hi)
    rcases List.mem_append.mp hi with h|h
    · have hle : u.idxOf i + 1 ≤ k := hk ▸ List.idxOf_lt_length_iff.mpr h
      have ix := List.idxOf_cons_ne u hai
      simpa [X,Y,code,h,ix,List.idxOf_append_of_mem h] using C.step _ hle
    · have h' : i = b := by simpa using h
      subst i
      simpa [X,Y,code,hb,Ne.symm hab,List.idxOf_append,hk] using C.wrap
  have heq : ∀ i, i ∉ (a :: (u ++ [b])) → X i = Y i := by
    intro i hi
    have hx : i ∉ (a :: u) := by
      intro h
      rcases List.mem_cons.mp h with h|h
      · exact hi (List.mem_cons.mpr (Or.inl h))
      · exact hi (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl h))))
    have hy : i ∉ (u ++ [b]) := fun h => hi (List.mem_cons_of_mem _ h)
    simp [X,Y,code,hx,hy]
  have hchanged : changed X Y = (a :: (u ++ [b])).toFinset := by
    ext i
    simp only [changed,Finset.mem_filter,Finset.mem_univ,true_and,List.mem_toFinset]
    constructor
    · exact fun h => by_contra fun hn => h (heq i hn)
    · intro h hxy
      have h' := hE i h
      rw [hxy] at h'
      exact ir _ h'
  constructor
  · intro i
    by_cases h : i ∈ (a :: (u ++ [b]))
    · exact Or.inr (hE i h)
    · exact Or.inl (heq i h)
  · change (changed X Y).card % 2 = 1
    rw [hchanged, List.toFinset_card_of_nodup hp]
    simp only [List.length_cons,List.length_append,List.length_nil,hk,Nat.zero_add]
    exact C.odd

theorem amplify (ir : ∀ x, ¬ E x x) (C : Circuit E k) (A : Type) [Fintype A] :
    ∃ M : ℕ, ∀ N > M, ∀ c : (Fin N → V) → A,
      ∃ x y, ProdEdge E x y ∧ c x = c y := by
  obtain ⟨M,hM⟩ := shiftBound k A
  refine ⟨M, ?_⟩
  intro N hn c
  by_contra h
  apply Nat.not_le_of_lt hn
  apply hM N (fun xs => c (code C.v xs))
  intro a u b hk hp heq
  exact h ⟨_,_,shiftEdge ir C a u b hk hp.nodup,heq⟩

end FCShift
#print axioms FCShift.amplify
