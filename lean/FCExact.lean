import FCLower
import FCLayer

/-!
The mathematical disjoint union of every finite nonempty slot vector.
The family of switches is an input: this module makes no automaticity claim.
-/
namespace FCExact
open AutoGraphs

structure Family where
  I : Type
  V : I → Type
  E : (i : I) → V i → V i → Prop
  n : I → ℕ
  ir : ∀ i v, ¬ E i v v

variable (F : Family)

structure Layer where
  m : ℕ
  pos : m > 0
  key : Fin m → F.I

def Block (L : Layer F) :=
  ((j : Fin L.m) → F.V (L.key j)) × ((j : Fin L.m) → Fin (F.n (L.key j)))

def blockEdge (L : Layer F) : Block F L → Block F L → Prop :=
  mixedPalette (FCLayer.ProdEdge (fun j => F.E (L.key j))) (fun j => F.n (L.key j))

def Vertex := (L : Layer F) × Block F L

inductive Edge : Vertex F → Vertex F → Prop
  | slot (L : Layer F) (x y : Block F L) (h : blockEdge F L x y) : Edge ⟨L,x⟩ ⟨L,y⟩

theorem by_layer (q : ℕ) :
    Nonempty (Coloring (Edge F) q) ↔ ∀ L : Layer F, Nonempty (Coloring (blockEdge F L) q) := by
  constructor
  · rintro ⟨c⟩ L
    refine ⟨⟨fun x => c.val ⟨L,x⟩, ?_⟩⟩
    intro x y h
    exact c.property (.slot L x y h)
  · intro h
    let c := fun L => Classical.choice (h L)
    refine ⟨⟨fun x => (c x.1).val x.2, ?_⟩⟩
    intro x y hxy
    cases hxy with
    | slot L a b he => exact (c L).property he

theorem edge_of_factor (i : F.I) (hi : 2 ≤ F.n i) (a b : F.V i) (he : F.E i a b) :
    ∃ x y, Edge F x y := by
  classical
  have hne : a ≠ b := by
    intro hab
    subst b
    exact F.ir i _ he
  let L : Layer F := ⟨1, Nat.zero_lt_one, fun _ => i⟩
  let x : Block F L := (fun _ => a, fun _ => (⟨0,by omega⟩ : Fin (F.n i)))
  let y : Block F L := (fun _ => b, fun _ => (⟨1,by omega⟩ : Fin (F.n i)))
  refine ⟨_,_,Edge.slot L x y ⟨⟨fun _ => Or.inr he,?_⟩,?_⟩⟩
  · change (FCLayer.changed (fun _ : Fin 1 => a) (fun _ => b)).card % 2 = 1
    simp [FCLayer.changed, hne]
  · intro j h
    have hz : (0 : ℕ) = 1 := congrArg (fun z : Fin (F.n i) => z.val) h
    omega

theorem floor_two (q : ℕ) (h : Nonempty (Coloring (Edge F) q))
    (hne : ∃ x y, Edge F x y) : 2 ≤ q := by
  obtain ⟨c⟩ := h
  obtain ⟨x,y,he⟩ := hne
  by_contra hq
  have heq : c.val x = c.val y := Fin.ext (by omega)
  exact c.property he heq

theorem dominates (q : ℕ) (h : Nonempty (Coloring (Edge F) q))
    (i : F.I) (k : ℕ) (C : FCShift.Circuit (F.E i) k) : F.n i ≤ q := by
  obtain ⟨M,hd⟩ := FCShift.saturate (F.ir i) C (F.n i)
  let L : Layer F := ⟨M+1, Nat.succ_pos _, fun _ => i⟩
  exact (hd (M+1) (Nat.lt_succ_self _) q).mp ((by_layer F q).mp h L)

/-- q colours suffice precisely when q is at least two and bounds all successful tests.
The semantic assumptions are only on individual factors, not on products. -/
theorem exactThreshold (hit : ℕ → Prop)
    (pass : ∀ n, hit n → ∃ i : F.I, F.n i = n ∧ ∃ k, Nonempty (FCShift.Circuit (F.E i) k))
    (fail : ∀ i, ¬ hit (F.n i) → Nonempty (Coloring (F.E i) 2))
    (seed : ∃ i : F.I, 2 ≤ F.n i ∧ ∃ a b, F.E i a b)
    (q : ℕ) :
    Nonempty (Coloring (Edge F) q) ↔ 2 ≤ q ∧ ∀ n, hit n → n ≤ q := by
  constructor
  · intro h
    obtain ⟨i,hi,a,b,he⟩ := seed
    refine ⟨floor_two F q h (edge_of_factor F i hi a b he),?_⟩
    intro n hn
    obtain ⟨j,hj,k,⟨C⟩⟩ := pass n hn
    exact hj ▸ dominates F q h j k C
  · rintro ⟨hq,hb⟩
    apply (by_layer F q).mpr
    intro L
    have hc := FCLayer.mixedUpper (fun j => F.E (L.key j)) (fun j => F.n (L.key j))
      q (fun j hj => fail _ (fun hp => Nat.not_le_of_lt hj (hb _ hp)))
    rw [max_eq_right hq] at hc
    exact hc

end FCExact
#print axioms FCExact.exactThreshold

namespace FCExact
open AutoGraphs

def hitSet (W : Set ℕ) (n : ℕ) : Prop := 0 < n ∧ Nonempty (Fin n ↪ W)

variable (F : Family) (W : Set ℕ)
  (pass : ∀ n, hitSet W n → ∃ i : F.I, F.n i = n ∧ ∃ k, Nonempty (FCShift.Circuit (F.E i) k))
  (fail : ∀ i, ¬ hitSet W (F.n i) → Nonempty (Coloring (F.E i) 2))
  (seed : ∃ i : F.I, 2 ≤ F.n i ∧ ∃ a b, F.E i a b)
include pass fail seed

theorem finiteExact [Fintype W] (q : ℕ) :
    Nonempty (Coloring (Edge F) q) ↔ max 2 (Fintype.card W) ≤ q := by
  rw [exactThreshold F (hitSet W) pass fail seed, max_le_iff]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro hb
    by_cases h : 0 < Fintype.card W
    · exact hb _ ⟨h, ⟨(Fintype.equivFin W).symm.toEmbedding⟩⟩
    · omega
  · intro h n hn
    obtain ⟨f⟩ := hn.2
    have hf := Fintype.card_le_of_injective f f.injective
    rw [Fintype.card_fin] at hf
    exact hf.trans h

theorem infiniteExact (hw : W.Infinite) (q : ℕ) :
    ¬ Nonempty (Coloring (Edge F) q) := by
  intro hc
  have hb := ((exactThreshold F (hitSet W) pass fail seed q).mp hc).2
  let g : Fin (q+1) ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  exact Nat.not_succ_le_self q (hb _ ⟨Nat.succ_pos q, ⟨g.trans (hw.natEmbedding W)⟩⟩)

theorem finIff :
    (∃ q : ℕ, Nonempty (Coloring (Edge F) q)) ↔ W.Finite := by
  constructor
  · rintro ⟨q,hc⟩
    by_contra hw
    exact infiniteExact F W pass fail seed hw q hc
  · intro hw
    letI : Finite W := Set.finite_coe_iff.mpr hw
    letI : Fintype W := Fintype.ofFinite _
    exact ⟨_,(finiteExact F W pass fail seed _).mpr (le_refl _)⟩

end FCExact
#print axioms FCExact.finiteExact
#print axioms FCExact.infiniteExact
#print axioms FCExact.finIff
