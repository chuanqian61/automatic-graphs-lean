import Tape

/-! A real fixed-width execution rejects overflow, without interpreting it as
    success. Extra blanks implement the original moving-window execution. -/
namespace FCWidth
open Tape
variable {Q G : Type}

def pad (m : Machine Q G) (c : Config Q G) (k : Nat) : Config Q G :=
  { c with right := c.right ++ List.replicate k m.blank }

theorem pad_width (m : Machine Q G) (c : Config Q G) (k : Nat) :
    width (pad m c k) = width c + k := by
  simp [pad,width,Nat.add_assoc]

def clipped (m : Machine Q G) (c : Config Q G) : Option (Config Q G) :=
  (next m c).bind fun d => if width d = width c then some d else none

theorem step_pad (m : Machine Q G) (c : Config Q G) (k : Nat) :
    clipped m (pad m c k) =
    (next m c).bind (fun d => if width d ≤ width c+k
      then some (pad m d (width c+k-width d)) else none) := by
  obtain ⟨l,q,a,z⟩ := c
  unfold clipped next
  change ((m.act q a).map _).bind _ = ((m.act q a).map _).bind _
  cases ha : m.act q a with
  | none => rfl
  | some t =>
    obtain ⟨p,b,d⟩ := t
    cases d <;> cases hl : l <;> cases hz : z <;> cases k <;>
      simp [applyMove,pad,width,List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] <;>
      congr 2 <;> try omega
    all_goals
      constructor
      · omega
      · rw [← List.replicate_succ]
        congr 1
        omega

/-- Genuine logical halting is read on the operation table, not the clipped
step. This explicitly prevents width exhaustion from masquerading as acceptance. -/
theorem genuine_preserved (m : Machine Q G) (c : Config Q G) (k : Nat) :
    m.act (pad m c k).q (pad m c k).head = none ↔ m.act c.q c.head = none :=
  Iff.rfl


theorem sound_run (m : Machine Q G) (n : Nat) (c d : Config Q G) (W : Nat)
    (hc : width c ≤ W)
    (hs : Frames.run (clipped m) (pad m c (W-width c)) n = some d) :
    ∃ v, Frames.run (next m) c n = some v ∧ width v ≤ W ∧ d = pad m v (W-width v) := by
  induction n generalizing c d with
  | zero =>
    refine ⟨c,rfl,hc,?_⟩
    exact (Option.some.inj hs).symm
  | succ n ih =>
    rw [Frames.run,step_pad,show width c+(W-width c)=W by omega] at hs
    cases he : next m c with
    | none => simp [he] at hs
    | some v =>
      by_cases hv : width v ≤ W
      · simp only [he,Option.some_bind,if_pos hv] at hs
        obtain ⟨w,hw,hwW,hd⟩ := ih v d hv hs
        exact ⟨w,by simpa [Frames.run,he] using hw,hwW,hd⟩
      · simp [he,hv] at hs

theorem complete_run (m : Machine Q G) (n : Nat) (c d : Config Q G)
    (hs : Frames.run (next m) c n = some d) :
    ∃ N, width c ≤ N ∧ width d ≤ N ∧ ∀ W ≥ N,
      Frames.run (clipped m) (pad m c (W-width c)) n = some (pad m d (W-width d)) := by
  induction n generalizing c d with
  | zero =>
    have h : c = d := Option.some.inj hs
    subst d
    exact ⟨width c,(Nat.le_refl _),(Nat.le_refl _),fun _ _ => rfl⟩
  | succ n ih =>
    cases he : next m c with
    | none => simp [Frames.run,he] at hs
    | some v =>
      have hvr : Frames.run (next m) v n = some d := by simpa [Frames.run,he] using hs
      obtain ⟨N,hv,hd,hN⟩ := ih _ _ hvr
      refine ⟨max (width c) N,Nat.le_max_left ..,Nat.le_trans hd (Nat.le_max_right ..),?_⟩
      intro W hW
      have hwc : width c ≤ W := Nat.le_trans (Nat.le_max_left ..) hW
      have hNW : N ≤ W := Nat.le_trans (Nat.le_max_right ..) hW
      rw [Frames.run,step_pad,show width c+(W-width c)=W by omega,he]
      simp only [if_pos (Nat.le_trans hv hNW),Option.some_bind]
      exact hN W hNW

/-- Existence of a genuine halt survives finite width, in both directions.
Uniform width isn't asserted; the bounded run must reach actual table failure. -/
theorem halts_exact (m : Machine Q G) (c : Config Q G) :
    (∃ n d, Frames.run (next m) c n = some d ∧ m.act d.q d.head = none) ↔
    ∃ W, width c ≤ W ∧ ∃ n d,
      Frames.run (clipped m) (pad m c (W-width c)) n = some d ∧ m.act d.q d.head = none := by
  constructor
  · rintro ⟨n,d,hr,hh⟩
    obtain ⟨N,hc,_,hn⟩ := complete_run m n c d hr
    exact ⟨N,hc,n,_,hn N (Nat.le_refl _),(genuine_preserved ..).mpr hh⟩
  · rintro ⟨W,hc,n,d,hr,hh⟩
    obtain ⟨v,hv,_,rfl⟩ := sound_run m n c d W hc hr
    exact ⟨n,v,hv,(genuine_preserved ..).mp hh⟩

#print axioms step_pad
#print axioms halts_exact
end FCWidth
