import ReversibleTape

namespace RevTape
open Tape History
variable {Q G : Type}

/-- Finite path with exact length, both endpoints specified. -/
inductive Walk (m : Machine Q G) : Nat → R Q G → R Q G → Prop
  | nil (x) : Walk m 0 x x
  | cons {x y z n} : J m x y → Walk m n y z → Walk m (n+1) x z

theorem Walk.snoc {m : Machine Q G} {n : Nat} {x y z : R Q G}
    (h : Walk m n x y) (k : J m y z) : Walk m (n+1) x z := by
  induction h with
  | nil => exact .cons k (.nil _)
  | cons a _ ih => exact .cons a (ih k)

theorem Walk.ends {m : Machine Q G} {n : Nat} {x z : R Q G}
    (h : Walk m (n+1) x z) : ∃ y, Walk m n x y ∧ J m y z := by
  induction n generalizing x z with
  | zero =>
    cases h with
    | cons a w =>
      cases w
      exact ⟨_,.nil _,a⟩
  | succ n ih =>
    cases h with
    | cons a w =>
      obtain ⟨_,u,v⟩ := ih w
      exact ⟨_,.cons a u,v⟩

theorem Walk.trace {m : Machine Q G} {n : Nat} {x y : R Q G} (h : Walk m n x y) :
    ∃ f : Nat → R Q G, f 0=x ∧ f n=y ∧ ∀ i, i<n → J m (f i) (f (i+1)) := by
  induction h with
  | nil x => exact ⟨fun _ => x,rfl,rfl,by simp⟩
  | cons a _ ih =>
    obtain ⟨f,hf,hz,hs⟩ := ih
    subst_vars
    refine ⟨fun i => match i with | 0 => _ | j+1 => f j,rfl,rfl,?_⟩
    intro i hi
    cases i with
    | zero => exact a
    | succ j => exact hs j (by omega)

theorem Walk.timed {m : Machine Q G} {n : Nat} {x y : R Q G} (h : Walk m n x y) :
    y.size=x.size ∧ y.tick=x.tick+n := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | cons a _ ih =>
    have hc := clock _ _ _ a
    constructor <;> omega

theorem Walk.posBound {m : Machine Q G} {n : Nat} {x y : R Q G} (h : Walk m (n+1) x y) :
    x.tick+(n+1)+2 ≤ x.size := by
  obtain ⟨z,hz,k,h1,h2,h3,h4,_⟩ := h.ends
  have := hz.timed
  omega

theorem frameStep {m : Machine Q G} {n t : Nat} {p q : Phase} {x y : Body Q G}
    (h : Motion m n (p,x) (q,y)) (hx : fit n x) (hy : fit n y) (ht : t<2*n+4) :
    J m (frame n p x t) (frame n q y (t+1)) :=
  ⟨n,rfl,rfl,rfl,ht,hx,hy,h⟩

theorem roundtrip (m : Machine Q G) (n k : Nat) (x : Body Q G) (t : Nat)
    (h : can (Frames.step (Tape.next m)) x.state (k+1))
    (hc : x.level+k=n) (ht : t+(2*k+4)≤2*n+4)
    (hl : x.stack.length+k≤2*n+4) (hw : Tape.width x.state+k≤2*n+4) :
    Walk m (2*k+4) (frame n .up x t) (frame n .down x (t+(2*k+4))) := by
  induction k generalizing x t with
  | zero =>
    have hf : fit n x := ⟨by omega,by omega,by omega⟩
    obtain ⟨y,hy,_⟩ := h
    have hn : Tape.next m x.state ≠ none := by
      unfold Frames.step at hy
      simp [hy]
    exact .cons (frameStep (.enter (by omega) hn) hf hf (by omega))
      (.cons (frameStep (.ab (by omega)) hf hf (by omega))
        (.cons (frameStep (.bc (by omega)) hf hf (by omega))
          (.cons (frameStep (.exit (by omega)) hf hf (by omega)) (.nil _))))
  | succ k ih =>
    obtain ⟨y,hy,hy'⟩ := h
    let z : Body Q G := ⟨y,label x.state::x.stack,x.level+1⟩
    have hz : Push m x z := ⟨hy,rfl,rfl⟩
    have hg := Tape.grow m _ _ hy
    have hf : fit n x := ⟨by omega,by omega,by omega⟩
    have hf' : fit n z := by simp only [fit,z,List.length_cons];omega
    have hh := ih z (t+1) hy' (by simp only [z];omega) (by omega)
      (by simp only [z,List.length_cons];omega) (by simp only [z];omega)
    have hhh := hh.snoc (frameStep (.pop hz) hf' hf (by omega))
    rw [show t+1+(2*k+4)+1=t+(2*(k+1)+4) by omega] at hhh
    rw [show 2*(k+1)+4=2*k+4+1+1 by omega]
    rw [show t+(2*k+4+1+1)=t+(2*(k+1)+4) by omega]
    exact .cons (frameStep (.go (by omega) hz) hf hf' (by omega)) hhh

theorem traverse (m : Machine Q G) (s : Config Q G) (n : Nat)
    (h : Frames.run (Tape.next m) s (n+1) ≠ none) (hw : Tape.width s ≤ n+4) :
    I s (first s n) ∧ Z s (last s n) ∧ Walk m (2*n+4) (first s n) (last s n) := by
  refine ⟨⟨n,by omega,rfl⟩,⟨n,by omega,rfl⟩,?_⟩
  have ht := roundtrip m n n (empty s) 0 ((Frames.operational ..).mpr h)
    (by simp [empty]) (by omega) (by simp [empty];omega) (by simpa [empty] using show Tape.width s+n ≤ 2*n+4 by omega)
  simpa [first,last] using ht

theorem forwardPrefix {m : Machine Q G} {n t k : Nat} {x : Body Q G} {z : R Q G}
    (h : Walk m k (frame n .up x t) z) (j : Nat) (hj : j≤k) (hn : x.level+j≤n) :
    can (Frames.step (Tape.next m)) x.state j := by
  induction j generalizing k x t with
  | zero => trivial
  | succ j ih =>
    cases h with
    | nil => omega
    | @cons _ y _ l a w =>
      obtain ⟨p,hs,hs',ht,_,_,_,hm⟩ := a
      change 2*n+6=2*p+6 at hs
      have : n=p := by omega
      subst p
      cases y with
      | mk b u v =>
        change u=t+1 at ht
        change v=2*n+6 at hs'
        subst u v
        change Motion m n (.up,x) b at hm
        cases hm with
        | enter => omega
        | @go _ y _ hp =>
          have he := hp.2.2
          exact ⟨y.state,hp.1,ih (x:=y) (t:=t+1) w (by omega) (by omega)⟩

theorem stop_bound (m : Machine Q G) (s : Config Q G) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t)
    {k : Nat} {x y : R Q G} (hi : I s x) (h : Walk m k x y) : k ≤ 2*t+4 := by
  obtain ⟨n,_,rfl⟩ := hi
  cases k with
  | zero => omega
  | succ k =>
    have hb := h.posBound
    change 0 + (k+1) + 2 ≤ 2*n+6 at hb
    by_cases small : n ≤ t
    · omega
    by_cases short : k < t
    · omega
    exact False.elim ((noMore (Frames.functional _) ht).2
      (forwardPrefix (x:=empty s) (n:=n) (t:=0) h (t+1) (by omega) (by simp [empty];omega)))

def hit (m : Machine Q G) (s : Config Q G) (i : Nat) (x : R Q G) :=
  ∃ u, I s u ∧ Walk m i u x

theorem shifted_hit (m : Machine Q G) (s : Config Q G) (i : Nat) {x y : R Q G} (h : J m x y) :
    hit m s i x ↔ hit m s (i+1) y := by
  constructor
  · rintro ⟨a,ha,w⟩
    exact ⟨a,ha,w.snoc h⟩
  · rintro ⟨a,ha,w⟩
    obtain ⟨b,hb,h'⟩ := w.ends
    exact ⟨a,ha,(backward _ _ _ _ h' h) ▸ hb⟩

theorem last_test (m : Machine Q G) (s : Config Q G) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t)
    {x y : R Q G} (h : J m x y) : ¬hit m s (2*t+4) x := by
  rintro ⟨_,ha,w⟩
  have := stop_bound _ _ _ ht ha (w.snoc h)
  omega

#print axioms traverse
#print axioms stop_bound
#print axioms shifted_hit
#print axioms last_test
end RevTape
