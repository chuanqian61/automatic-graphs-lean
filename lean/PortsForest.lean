import ForestGeometry
import PortsRC

namespace PortsRC
open Machines ForestWalk
variable {A B : Type}

def base (d : DFA A) (s r : A → B) (x y : List B) :=
  port d s r x y ∨ port d s r y x

def arc (d : DFA A) (s r : A → B) (u v : List A) :=
  acc d u ∧ acc d v ∧ (line s r u v ∨ line s r v u)

def faithful (d : DFA A) (s : A → B) :=
  ∀ u v, acc d u → acc d v → u.map s = v.map s → u = v

theorem functional {d : DFA A} {s r : A → B} (hs : faithful d s)
    {u v w} (huv : port d s r u v) (huw : port d s r u w) : v=w := by
  obtain ⟨a,ha,rfl,rfl⟩ := huv
  obtain ⟨b,hb,h,rfl⟩ := huw
  rw [hs b a hb ha h]

theorem line_functional {d : DFA A} {s r : A → B} (hs : faithful d s)
    {u v w} (hv : acc d v) (hw : acc d w) (huv : line s r u v) (huw : line s r u w) : v=w :=
  hs v w hv hw (huv.symm.trans huw)

theorem arc_image {d : DFA A} {s r : A → B} {u v}
    (h : arc d s r u v) : base d s r (u.map s) (v.map s) := by
  rcases h with ⟨hu,hv,h|h⟩
  · exact .inl ⟨u,hu,rfl,h⟩
  · exact .inr ⟨v,hv,rfl,h⟩

theorem induced {d : DFA A} {s r : A → B} (hs : faithful d s) {u v}
    (hu : acc d u) (hv : acc d v) :
    arc d s r u v ↔ base d s r (u.map s) (v.map s) := by
  refine ⟨arc_image, fun h => ⟨hu,hv,?_⟩⟩
  rcases h with h|h
  · exact .inl (functional hs ⟨u,hu,rfl,rfl⟩ h)
  · exact .inr (functional hs ⟨v,hv,rfl,rfl⟩ h)

theorem along {d : DFA A} {s r : A → B}
    {p : Nat → List A} {k} (h : Path (arc d s r) p k) :
    Path (base d s r) (fun i => (p i).map s) k := fun i hi => arc_image (h i hi)

theorem inherits_tree {d : DFA A} {s r : A → B} (hs : faithful d s)
    (fr : TreeLike (base d s r)) : TreeLike (arc d s r) := by
  refine ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩,
    fun _ h => fr.loopless _ (arc_image h),?_⟩
  intro p k hk hp he hd
  apply fr.noCycle _ k hk (along hp) (congrArg (List.map s) he)
  intro i j hij hj e
  exact hd i j hij hj (hs _ _ (hp i (by omega)).1 (hp j hj).1 e)

def diameterAtMost (E : List A → List A → Prop) (N b : Nat) :=
  ∀ (p : Nat → List A) k, Path E p k → (p 0).length = N →
    ∃ q m, Path E q m ∧ p 0 = q 0 ∧ p k = q m ∧ m ≤ b

/-- Remove backtracks, preserving the original endpoints. -/
theorem simplify_path {X : Type} {E : X → X → Prop}
    {p : Nat → X} {k : Nat} (hp : Path E p k) :
    ∃ q m, Path E q m ∧ p 0 = q 0 ∧ p k = q m ∧ NoTurn q m := by
  induction k using Nat.strongRecOn generalizing p with
  | ind k ih =>
    by_cases h : NoTurn p k
    · exact ⟨p,k,hp,rfl,rfl,h⟩
    have hs : ∃ i, i < k-1 ∧ p i = p (i+2) := by
      apply Classical.byContradiction
      intro hc
      exact h (fun i hi he => hc ⟨i,hi,he⟩)
    obtain ⟨i,hi,he⟩ := hs
    let u := fun j => if j < i then p j else p (j+2)
    have lo (j : Nat) (hj : j ≤ i) : u j = p j := by
      by_cases e : j=i
      · subst j; simpa [u] using he.symm
      exact if_pos (by omega)
    have high (j : Nat) (hj : i ≤ j) : u j = p (j+2) := if_neg (by omega)
    have hu : Path E u (k-2) := by
      intro j hj
      by_cases e : j < i
      · rw [lo j (by omega),lo (j+1) (by omega)]
        exact hp j (by omega)
      rw [high j (by omega),high (j+1) (by omega)]
      exact hp (j+2) (by omega)
    obtain ⟨q,m,hq,h0,hm,ht⟩ := ih (k-2) (by omega) hu
    rw [lo 0 (by omega)] at h0
    rw [high (k-2) (by omega),show k-2+2=k by omega] at hm
    exact ⟨q,m,hq,h0,hm,ht⟩

theorem inherits_diameter {d : DFA A} {s r : A → B} (hs : faithful d s)
    (fr : TreeLike (base d s r)) {n b : Nat}
    (h : diameterAtMost (base d s r) n b) :
    diameterAtMost (arc d s r) n b := by
  intro p k hp hl
  obtain ⟨q,m,hq,h0,hm,ht⟩ := simplify_path hp
  refine ⟨q,m,hq,h0,hm,?_⟩
  have nt : NoTurn (fun i => (q i).map s) m := by
    intro i hi eq
    have hlast : acc d (q (i+2)) := (hq (i+1) (by omega)).2.1
    exact ht i hi (hs _ _ (hq i (by omega)).1 hlast eq)
  obtain ⟨u,j,hu,hstart,hend,hb⟩ := h _ _ (along hq) (by simp [← h0,hl])
  exact Nat.le_trans (geodesic fr (along hq) nt hu hstart hend) hb

/-- Induced names inherit the same given coloring, not just some partition. -/
theorem inherits_colors {d : DFA A} {s r : A → B} {C : Type} (c : List B → C)
    (h : ∀ x y, base d s r x y → c x ≠ c y) :
    ∀ u v, arc d s r u v → c (u.map s) ≠ c (v.map s) :=
  fun _ _ he => h _ _ (arc_image he)

#print axioms induced
#print axioms inherits_tree
#print axioms inherits_diameter
end PortsRC
