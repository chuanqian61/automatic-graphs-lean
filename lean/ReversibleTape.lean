import Tape
import RawHistory

namespace RevTape
open Tape History
variable {Q G : Type}

/- A real reversible history for the growing tape model. The two boundary flags
   distinguish a stationary left-boundary move from a genuine left move, and
   a fresh appended blank from a pre-existing rightmost blank. -/
abbrev Label (Q G : Type) := Q × G × Bool × Bool

def label (x : Config Q G) : Label Q G :=
  (x.q, x.head, x.leftRev.isEmpty, x.right.isEmpty)

theorem recoverMove (m : Machine Q G) (x y : Config Q G) (q : Q) (g : G) (d : Move)
    (hl : label x = label y) (he : applyMove m x q g d = applyMove m y q g d) : x=y := by
  obtain ⟨l,s,a,r⟩ := x
  obtain ⟨k,t,b,u⟩ := y
  simp only [label,Prod.mk.injEq] at hl
  obtain ⟨rfl,rfl,hk,hu⟩ := hl
  cases d with
  | stay => simpa [applyMove] using he
  | left =>
    cases l <;> cases k <;> simp [applyMove] at hk he ⊢ <;> simp_all
  | right =>
    cases r <;> cases u <;> simp [applyMove] at hu he ⊢ <;> simp_all

theorem recoverStep (m : Machine Q G) (x y z : Config Q G) (hl : label x = label y)
    (hx : next m x = some z) (hy : next m y = some z) : x=y := by
  have eq : m.act x.q x.head = m.act y.q y.head := by
    simp only [label,Prod.mk.injEq] at hl
    rw [hl.1,hl.2.1]
  unfold next at hx hy
  rw [←eq] at hy
  cases h : m.act x.q x.head with
  | none => simp [h] at hx
  | some v =>
    obtain ⟨q,g,d⟩ := v
    rw [h] at hx hy
    exact recoverMove m x y q g d hl (Option.some.inj (hx.trans hy.symm))

structure Body (Q G : Type) where
  state : Config Q G
  stack : List (Label Q G)
  level : Nat

inductive Phase where
  | up | a | b | c | down
abbrev Cell (Q G : Type) := Phase × Body Q G
abbrev R (Q G : Type) := Row (Cell Q G)

def Push (m : Machine Q G) (x y : Body Q G) : Prop :=
  next m x.state = some y.state ∧ y.stack=label x.state::x.stack ∧ y.level=x.level+1

theorem push_fwd (m : Machine Q G) {x y z : Body Q G}
    (h : Push m x y) (k : Push m x z) : y=z := by
  cases y; cases z
  simp only [Body.mk.injEq]
  exact ⟨Option.some.inj (h.1.symm.trans k.1),h.2.1.trans k.2.1.symm,h.2.2.trans k.2.2.symm⟩

theorem push_bwd (m : Machine Q G) {x y z : Body Q G}
    (h : Push m y x) (k : Push m z x) : y=z := by
  cases y; cases z
  have eq := List.cons.inj (h.2.1.symm.trans k.2.1)
  simp only [Body.mk.injEq]
  exact ⟨recoverStep m _ _ _ eq.1 h.1 k.1,eq.2,Nat.succ.inj (h.2.2.symm.trans k.2.2)⟩

/-- In the even width W=2n+4, the even clock D=2*level+4.
    Its track is separate from the history, even on unreachable rows. -/
inductive Motion (m : Machine Q G) (n : Nat) : Cell Q G → Cell Q G → Prop
  | go {x y : Body Q G} : x.level < n → Push m x y → Motion m n (.up,x) (.up,y)
  | enter {x : Body Q G} : x.level = n → next m x.state ≠ none → Motion m n (.up,x) (.a,x)
  | ab {x : Body Q G} : x.level = n → Motion m n (.a,x) (.b,x)
  | bc {x : Body Q G} : x.level = n → Motion m n (.b,x) (.c,x)
  | exit {x : Body Q G} : x.level = n → Motion m n (.c,x) (.down,x)
  | pop {x y : Body Q G} : Push m y x → Motion m n (.down,x) (.down,y)

theorem motion_fwd {m : Machine Q G} {n : Nat} {x y z : Cell Q G}
    (h : Motion m n x y) (k : Motion m n x z) : y=z := by
  cases h <;> cases k <;> first | rfl | omega | skip
  · exact congrArg (Prod.mk Phase.up) (push_fwd m (by assumption) (by assumption))
  · exact congrArg (Prod.mk Phase.down) (push_bwd m (by assumption) (by assumption))

def fit (n : Nat) (x : Body Q G) : Prop :=
  x.level ≤ n ∧ x.stack.length ≤ 2*n+4 ∧ Tape.width x.state ≤ 2*n+4

theorem motion_bwd {m : Machine Q G} {n : Nat} {x y z : Cell Q G}
    (h : Motion m n y x) (k : Motion m n z x)
    (hy : fit n y.2) (hz : fit n z.2) : y=z := by
  cases h <;> cases k <;> first | rfl | skip
  · exact congrArg (Prod.mk Phase.up) (push_bwd m (by assumption) (by assumption))
  · simp only [fit] at hy hz
    unfold Push at *
    omega
  · simp only [fit] at hy hz
    unfold Push at *
    omega
  · exact congrArg (Prod.mk Phase.down) (push_fwd m (by assumption) (by assumption))

def J (m : Machine Q G) (x y : R Q G) : Prop :=
  ∃ n, x.size=2*n+6 ∧ y.size=x.size ∧ y.tick=x.tick+1 ∧ y.tick≤2*n+4 ∧
    fit n x.payload.2 ∧ fit n y.payload.2 ∧ Motion m n x.payload y.payload

theorem clock (m : Machine Q G) (x y : R Q G) (h : J m x y) :
    y.tick=x.tick+1 ∧ y.size=x.size := by
  obtain ⟨_,_,hs,ht,_⟩ := h
  exact ⟨ht,hs⟩

theorem forward (m : Machine Q G) (x y z : R Q G) (h : J m x y) (k : J m x z) : y=z := by
  obtain ⟨n,hx,hy,ht,_,_,_,a⟩ := h
  obtain ⟨l,hh,hz,hu,_,_,_,b⟩ := k
  have hl : n=l := by omega
  subst l
  have he := motion_fwd a b
  cases y; cases z; simp_all

theorem backward (m : Machine Q G) (x y z : R Q G) (h : J m y x) (k : J m z x) : y=z := by
  obtain ⟨n,hx,hy,ht,_,fy,_,a⟩ := h
  obtain ⟨l,hh,hz,hu,_,fz,_,b⟩ := k
  have hl : n=l := by omega
  subst l
  have he := motion_bwd a b fy fz
  have ht' : y.tick=z.tick := by omega
  have hs' : y.size=z.size := by omega
  cases y; cases z; simp_all

def frame (n : Nat) (p : Phase) (x : Body Q G) (t : Nat) : R Q G := ⟨(p,x),t,2*n+6⟩
def empty (s : Config Q G) : Body Q G := ⟨s,[],0⟩
def first (s : Config Q G) (n : Nat) := frame n .up (empty s) 0
def last (s : Config Q G) (n : Nat) := frame n .down (empty s) (2*n+4)

def I (s : Config Q G) (x : R Q G) : Prop := ∃ n, Tape.width s ≤ 2*n+4 ∧ x=first s n
def Z (s : Config Q G) (x : R Q G) : Prop := ∃ n, Tape.width s ≤ 2*n+4 ∧ x=last s n

theorem I_exists (s : Config Q G) (n : Nat) (h : Tape.width s ≤ 2*n+4) :
    ∃ u, I s u ∧ u.size = 2*n+6 := ⟨_,⟨n,h,rfl⟩,rfl⟩
theorem Z_exists (s : Config Q G) (n : Nat) (h : Tape.width s ≤ 2*n+4) :
    ∃ u, Z s u ∧ u.size = 2*n+6 := ⟨_,⟨n,h,rfl⟩,rfl⟩

theorem uniqueI (s : Config Q G) (x y : R Q G) (h : I s x) (k : I s y) (he : x.size=y.size) : x=y := by
  obtain ⟨n,_,rfl⟩ := h
  obtain ⟨l,_,rfl⟩ := k
  change 2*n+6=2*l+6 at he
  exact congrArg (first s) (by omega)
theorem uniqueZ (s : Config Q G) (x y : R Q G) (h : Z s x) (k : Z s y) (he : x.size=y.size) : x=y := by
  obtain ⟨n,_,rfl⟩ := h
  obtain ⟨l,_,rfl⟩ := k
  change 2*n+6=2*l+6 at he
  exact congrArg (last s) (by omega)

theorem sizeI (s : Config Q G) (x : R Q G) (h : I s x) : ∃ n, x.size=2*n+6 := by
  obtain ⟨n,_,rfl⟩ := h
  exact ⟨n,rfl⟩
theorem sizeZ (s : Config Q G) (x : R Q G) (h : Z s x) : ∃ n, x.size=2*n+6 := by
  obtain ⟨n,_,rfl⟩ := h
  exact ⟨n,rfl⟩
theorem startTick (s : Config Q G) (x : R Q G) (h : I s x) : x.tick=0 := by
  obtain ⟨_,_,rfl⟩ := h
  rfl
theorem endTick (s : Config Q G) (x : R Q G) (h : Z s x) : x.size=x.tick+2 := by
  obtain ⟨_,_,rfl⟩ := h
  rfl

end RevTape
