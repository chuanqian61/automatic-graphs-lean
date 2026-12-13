import FCCompiledSwitch
import FCWidth

namespace FCBounded
open Tape FCWidth FCSwitch
variable {Q G : Type} (m : Tape.Machine Q G) (r : ℕ) (hr : 0 < r)
abbrev Row (Q G : Type) (W : ℕ) := {c : Config Q G // width c = W}
abbrev State (Q G : Type) (r W : ℕ) := Fin (r+1) × Row Q G W
variable {W : ℕ}

def step (x y : State Q G r W) : Prop :=
  (x.1.val < r ∧ y.1.val = x.1.val+1 ∧ y.2 = x.2) ∨
  (x.1.val = r ∧ y.1.val = r ∧ clipped m x.2.val = some y.2.val)

def final (x : State Q G r W) : Prop :=
  x.1.val = r ∧ m.act x.2.val.q x.2.val.head = none

theorem functional {x y z : State Q G r W} (h : step m r x y) (g : step m r x z) :
    y = z := by
  rcases h with ⟨h1,h2,h3⟩|⟨h1,h2,h3⟩ <;> rcases g with ⟨g1,g2,g3⟩|⟨g1,g2,g3⟩
  · exact Prod.ext (Fin.ext (h2.trans g2.symm)) (h3.trans g3.symm)
  · omega
  · omega
  · exact Prod.ext (Fin.ext (h2.trans g2.symm)) (Subtype.ext (Option.some.inj (h3.symm.trans g3)))

theorem terminal {x y : State Q G r W} (h : step m r x y) : ¬ final m r x := by
  rintro ⟨hx,ha⟩
  rcases h with ⟨h1,_,_⟩|⟨_,_,h2⟩
  · omega
  · simp [clipped,next,ha] at h2

def machine (hr : 0 < r) (x : Row Q G W) : FCSwitch.Machine where
  V := State Q G r W
  S := step m r
  det := functional m r
  Accept := final m r
  sink := terminal m r
  start := (⟨0,Nat.succ_pos r⟩, x)
  init := fun h => Nat.ne_of_lt hr h.1

def prelude (x : Row Q G W) : Prelude (machine m r hr x) r where
  d := fun v => v.1.val
  start := rfl
  endpt := fun _ h => h.1
  slow := by
    intro a b h
    rcases h with ⟨_,h,_⟩|⟨ha,hb,_⟩
    · exact Or.inr h
    · exact Or.inl (hb.trans ha.symm)

def ready (x : Row Q G W) : State Q G r W := (⟨r,Nat.lt_succ_self r⟩, x)

theorem seed (x : Row Q G W) : ∃ a b, (machine m r hr x).S a b :=
  ⟨(⟨0,Nat.succ_pos r⟩,x),(⟨1,Nat.succ_lt_succ hr⟩,x),Or.inl ⟨hr,rfl,rfl⟩⟩

theorem prelude_hits (x : Row Q G W) (d : ℕ) (hd : d ≤ r) :
    Hits (machine m r hr x) (⟨d,Nat.lt_succ_of_le hd⟩,x) ↔
    Hits (machine m r hr x) (ready r x) := by
  induction hd using Nat.decreasingInduction with
  | self => exact Iff.rfl
  | of_succ d hd ih =>
    have h : step m r ((⟨d,by omega⟩,x) : State Q G r W) (⟨d+1,by omega⟩,x) :=
      Or.inl ⟨hd,rfl,rfl⟩
    exact (hits_step _ h).trans ih

theorem clipped_width (x y : Config Q G) (h : clipped m x = some y) :
    width y = width x := by
  unfold clipped at h
  cases hs : next m x with
  | none => simp [hs] at h
  | some z =>
    simp only [hs,Option.some_bind] at h
    split at h
    · obtain rfl := Option.some.inj h
      assumption
    · contradiction

def finishes (x : Config Q G) : Prop :=
  ∃ n d, Frames.run (clipped m) x n = some d ∧ m.act d.q d.head = none

theorem forward (x : Row Q G W) (T : ℕ) (p : ℕ → State Q G r W)
    (hp : (p 0).1.val = r) (ha : final m r (p T))
    (hs : ∀ i < T, step m r (p i) (p (i+1))) : finishes m (p 0).2.val := by
  induction T generalizing p with
  | zero => exact ⟨0,_,rfl,ha.2⟩
  | succ T ih =>
    rcases hs 0 (Nat.succ_pos T) with ⟨hl,_,_⟩|⟨_,hr1,he⟩
    · omega
    obtain ⟨n,d,hn,hf⟩ := ih (fun i => p (i+1)) hr1 ha
      (fun i hi => hs _ (Nat.succ_lt_succ hi))
    exact ⟨n+1,d,by rw [Frames.run,he]; exact hn,hf⟩

theorem reverse (x y : Row Q G W) (h : finishes m y.val) :
    Hits (machine m r hr x) (ready r y) := by
  obtain ⟨n,d,hn,hf⟩ := h
  induction n generalizing y with
  | zero =>
    obtain rfl := Option.some.inj hn
    exact accept_hits _ ⟨rfl,hf⟩
  | succ n ih =>
    cases he : clipped m y.val with
    | none => simp [Frames.run,he] at hn
    | some z =>
      let z' : Row Q G W := ⟨z,(clipped_width m _ _ he).trans y.property⟩
      have hs : step m r (ready r y) (ready r z') := Or.inr ⟨rfl,rfl,he⟩
      exact (hits_step _ hs).mpr (ih z' (by simpa [Frames.run,he] using hn))

theorem hit_iff (x : Row Q G W) :
    Hits (machine m r hr x) (machine m r hr x).start ↔ finishes m x.val := by
  rw [show (machine m r hr x).start = ((⟨0,Nat.succ_pos r⟩,x) : State Q G r W) from rfl,
      prelude_hits m r hr x 0 (Nat.zero_le _)]
  constructor
  · rintro ⟨T,p,hp,ha,hs⟩
    have h0 : (p 0).1.val = r := by rw [hp]; rfl
    have h := forward m r x T p h0 ha hs
    rw [hp] at h
    exact h
  · exact reverse m r hr x x

end FCBounded
#print axioms FCBounded.hit_iff
