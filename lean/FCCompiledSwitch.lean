import FCSwitch
import FCWheel

/-! All slot vectors, with the real one-step midpoint relation, acceptance star and labels.
Still abstract as to the word encoding, the Turing machine and the DFA compiler. -/
namespace FCSwitch
open AutoGraphs FCGirth

structure Prelude (M : Machine) (r : ℕ) where
  d : M.V → ℕ
  start : d M.start = 0
  endpt : ∀ x, M.Accept x → d x = r
  slow : ∀ x y, M.S x y → d y = d x ∨ d y = d x + 1

variable {M : Machine} {r : ℕ}

/-- Stage of original states, with the extra possibility of height 2r+1 for
the midpoint of a same-stage transition after all compulsory steps. -/
def height (P : Prelude M r) : Vertex M → ℕ
  | .inl x => 2 * P.d x
  | .inr y => 2 * P.d y.val + 1

theorem map_step (P : Prelude M r) (x y : Vertex M) (h : Edge M x y) :
    FCWheel.Step r (height P x) (height P y) := by
  cases x <;> cases y <;> simp only [Edge] at h <;> simp only [height, FCWheel.Step]
  · rcases h with ⟨rfl,ha⟩|⟨rfl,ha⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by rw [P.start],by rw [P.endpt _ ha]⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨by rw [P.start],by rw [P.endpt _ ha]⟩))
  · rcases h with rfl|hs
    · exact Or.inl rfl
    · have hd := P.slow _ _ hs
      omega
  · rcases h with rfl|hs
    · exact Or.inr (Or.inl rfl)
    · have hd := P.slow _ _ hs
      omega

theorem safeSwitch (P : Prelude M r) : Safe (Edge M) (2*r+1) := by
  intro n x w hn
  exact FCWheel.safe r _ _ (mapWalk (height P) (map_step P) w) hn

theorem symm (M : Machine) (x y : Vertex M) (h : Edge M x y) : Edge M y x := by
  cases x <;> cases y <;> simp only [Edge] at h ⊢
  · exact Or.symm h
  · exact h
  · exact h

structure Library where
  I : Type
  n : I → ℕ
  switch : I → Machine

variable (L : Library)

def family : FCExact.Family :=
  ⟨L.I, fun i => Vertex (L.switch i), fun i => Edge (L.switch i), L.n, fun i => irrefl (L.switch i)⟩

abbrev Full := FCExact.Edge (family L)

def Seed : Prop := ∃ i, 2 ≤ L.n i ∧ ∃ x y, (L.switch i).S x y

theorem seeded (h : Seed L) :
    ∃ i, 2 ≤ (family L).n i ∧ ∃ a b, (family L).E i a b := by
  obtain ⟨i,hi,x,y,hxy⟩ := h
  exact ⟨i,hi,seed (L.switch i) hxy⟩

theorem isolatedGirth (p : ∀ i, Prelude (L.switch i) r) :
    Safe (Full L) (2*r+1) := safeTotal (F := family L) (fun i => safeSwitch (p i))

theorem clique (p : ∀ i, Prelude (L.switch i) r) (hr : 2 ≤ r) (h : Seed L) :
    HasClique (Full L) 2 ∧ ∀ k, HasClique (Full L) k → k ≤ 2 :=
  cliqueTwo (F := family L) (fun i => safeSwitch (p i)) (by omega)
    (fun i => symm (L.switch i)) (seeded L h)

variable (W : Set ℕ)

/-- Semantic interface for an enumerator: n distinct outputs correspond to
an accepted finite computation in some width with that n. -/
def Threshold : Prop := ∀ n, FCExact.hitSet W n ↔
  ∃ i, L.n i = n ∧ Hits (L.switch i) (L.switch i).start

theorem pass (h : Threshold L W) (n : ℕ) (hn : FCExact.hitSet W n) :
    ∃ i, (family L).n i = n ∧ ∃ k, Nonempty (FCShift.Circuit ((family L).E i) k) := by
  obtain ⟨i,hi,hits⟩ := (h n).mp hn
  exact ⟨i,hi,hits_circuit (L.switch i) hits⟩

theorem fail (h : Threshold L W) (i : L.I) (hn : ¬ FCExact.hitSet W (L.n i)) :
    Nonempty (Coloring ((family L).E i) 2) :=
  misses_bipartite (L.switch i) (fun hit => hn ((h _).mpr ⟨i,rfl,hit⟩))

theorem finiteExact [Fintype W] (h : Threshold L W) (s : Seed L) (q : ℕ) :
    Nonempty (Coloring (Full L) q) ↔ max 2 (Fintype.card W) ≤ q :=
  FCExact.finiteExact (family L) W (pass L W h) (fail L W h) (seeded L s) q

theorem infiniteExact (h : Threshold L W) (s : Seed L) (hw : W.Infinite) (q : ℕ) :
    ¬ Nonempty (Coloring (Full L) q) :=
  FCExact.infiniteExact (family L) W (pass L W h) (fail L W h) (seeded L s) hw q

theorem finIff (h : Threshold L W) (s : Seed L) :
    (∃ q, Nonempty (Coloring (Full L) q)) ↔ W.Finite :=
  FCExact.finIff (family L) W (pass L W h) (fail L W h) (seeded L s)

end FCSwitch
#print axioms FCSwitch.isolatedGirth
#print axioms FCSwitch.clique
#print axioms FCSwitch.finiteExact
#print axioms FCSwitch.infiniteExact
#print axioms FCSwitch.finIff
