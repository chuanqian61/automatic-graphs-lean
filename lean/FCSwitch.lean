import FCExact

/-! Clock-free parity switch. No finite, acyclic or injectivity assumption. -/
namespace FCSwitch
open AutoGraphs

structure Machine where
  V : Type
  S : V → V → Prop
  det : ∀ {x y z}, S x y → S x z → y = z
  Accept : V → Prop
  sink : ∀ {x y}, S x y → ¬ Accept x
  start : V
  init : ¬ Accept start

variable (M : Machine)

/-- All states on or off the initial orbit. -/
def Hits (x : M.V) : Prop :=
  ∃ (T : ℕ) (p : ℕ → M.V), p 0 = x ∧ M.Accept (p T) ∧
    ∀ i < T, M.S (p i) (p (i+1))

theorem accept_hits {x : M.V} (hx : M.Accept x) : Hits M x :=
  ⟨0, fun _ => x, rfl, hx, fun _ hi => False.elim (Nat.not_lt_zero _ hi)⟩

theorem hits_step {x y : M.V} (h : M.S x y) : Hits M x ↔ Hits M y := by
  constructor
  · rintro ⟨T,p,hp,ha,hs⟩
    cases T with
    | zero => exact False.elim (M.sink h (hp ▸ ha))
    | succ t =>
      have hs0 := hs 0 (Nat.succ_pos t)
      rw [hp] at hs0
      exact ⟨t,fun i => p (i+1),M.det hs0 h,ha,fun i hi => hs (i+1) (Nat.succ_lt_succ hi)⟩
  · rintro ⟨T,p,hp,ha,hs⟩
    refine ⟨T+1,(fun | 0 => x | i+1 => p i),rfl,ha,?_⟩
    intro i hi
    cases i with
    | zero => change M.S x (p 0); rw [hp]; exact h
    | succ t => exact hs t (Nat.lt_of_succ_lt_succ hi)

/-- A midpoint is a separate name for a source with a successor, not a destination. -/
abbrev Vertex := Sum M.V {x : M.V // ∃ y, M.S x y}

def Edge : Vertex M → Vertex M → Prop
  | .inl x, .inl y => (x = M.start ∧ M.Accept y) ∨ (y = M.start ∧ M.Accept x)
  | .inl x, .inr y => x = y.val ∨ M.S y.val x
  | .inr x, .inl y => y = x.val ∨ M.S x.val y
  | .inr _, .inr _ => False

theorem irrefl (x : Vertex M) : ¬ Edge M x x := by
  cases x with
  | inl v =>
    change ¬ ((v = M.start ∧ M.Accept v) ∨ (v = M.start ∧ M.Accept v))
    rintro (⟨rfl,h⟩|⟨rfl,h⟩) <;> exact M.init h
  | inr _ => exact id

theorem seed {x y : M.V} (h : M.S x y) : ∃ a b, Edge M a b :=
  ⟨.inl x,.inr ⟨x,y,h⟩,Or.inl rfl⟩

open Classical in
noncomputable def paint : Vertex M → Fin 2
  | .inl x => if Hits M x then 1 else 0
  | .inr y => if Hits M y.val then 0 else 1

theorem misses_bipartite (h : ¬ Hits M M.start) :
    Nonempty (Coloring (Edge M) 2) := by
  classical
  refine ⟨⟨paint M, ?_⟩⟩
  intro x y he
  cases x <;> cases y <;> simp only [Edge] at he
  · rcases he with ⟨rfl,hb⟩|⟨rfl,hb⟩ <;> simp [paint,h,accept_hits M hb]
  · rename_i a b
    have hh : Hits M b.val ↔ Hits M a := by
      rcases he with rfl|hs
      · exact Iff.rfl
      · exact hits_step M hs
    by_cases ha : Hits M a <;> simp [paint,hh,ha]
  · rename_i a b
    have hh : Hits M a.val ↔ Hits M b := by
      rcases he with rfl|hs
      · exact Iff.rfl
      · exact hits_step M hs
    by_cases hb : Hits M b <;> simp [paint,hh,hb]

open Classical in
noncomputable def stagger (p : ℕ → M.V) (j : ℕ) : Vertex M :=
  if j % 2 = 0 then .inl (p (j/2))
  else if h : ∃ y, M.S (p (j/2)) y then .inr ⟨p (j/2),h⟩
  else .inl M.start

theorem even (p : ℕ → M.V) (i : ℕ) : stagger M p (2*i) = .inl (p i) := by
  simp [stagger]

theorem odd (p : ℕ → M.V) (i : ℕ) (h : M.S (p i) (p (i+1))) :
    stagger M p (2*i+1) = .inr ⟨p i,p (i+1),h⟩ := by
  have hd : (2*i+1)/2 = i := by omega
  have ho : (2*i+1)%2 ≠ 0 := by omega
  have he : ∃ y, M.S (p i) y := ⟨_,h⟩
  simp [stagger,ho,hd,he]

theorem hits_circuit (h : Hits M M.start) :
    ∃ k, Nonempty (FCShift.Circuit (Edge M) k) := by
  obtain ⟨T,p,hp,ha,hs⟩ := h
  have ht : 0 < T := by
    by_contra hz
    have hz' : T = 0 := by omega
    rw [hz',hp] at ha
    exact M.init ha
  refine ⟨2*T-1,⟨⟨stagger M p,?_,?_,by omega⟩⟩⟩
  · intro j hj
    let i := j/2
    have hi : i < T := by unfold i; omega
    have hi' := hs i hi
    by_cases hpar : j % 2 = 0
    · have he : j = 2*i := by unfold i; omega
      rw [he, even, odd M p i hi']
      exact Or.inl rfl
    · have he : j = 2*i+1 := by unfold i; omega
      rw [he, show 2*i+1+1 = 2*(i+1) by omega, even, odd M p i hi']
      exact Or.inr hi'
  · rw [show 2*T-1+1 = 2*T by omega,even,show (0:ℕ) = 2*0 by rfl,even]
    exact Or.inl ⟨hp,ha⟩

end FCSwitch
#print axioms FCSwitch.hits_circuit
#print axioms FCSwitch.misses_bipartite
