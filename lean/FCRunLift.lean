import FCKeyHits

namespace FCKey
open Tape FCWidth FCSwitch FCTapeAdapter
variable {A P Q G : Type} (r : ℕ) (m : Tape.Machine Q G) (q₀ : Q)
abbrev Stage := Fin (r+1)
def stage (i : ℕ) (h : i ≤ r) : Stage r := ⟨i,Nat.lt_succ_of_le h⟩
def lifted : Tape.Machine (Stage r × Q) G where
  start := (stage r 0 (Nat.zero_le _),q₀)
  blank := m.blank
  act z a := if h : z.1.val < r then
    some ((stage r (z.1.val+1) h, z.2),a,.stay)
    else (m.act z.2 a).map fun (q,b,d) => ((z.1,q),b,d)

def wrap (j : Stage r) (c : Config Q G) : Config (Stage r × Q) G :=
  ⟨c.leftRev,(j,c.q),c.head,c.right⟩

theorem final_step (c : Config Q G) :
    let j := stage r r (le_refl r)
    next (lifted r m q₀) (wrap r j c) = (next m c).map (wrap r j) := by
  obtain ⟨l,q,a,t⟩ := c
  simp only [next,lifted,wrap,stage,lt_self_iff_false,dif_neg,not_false_eq_true]
  cases h : m.act q a with
  | none => rfl
  | some z =>
    obtain ⟨q',a',d⟩ := z
    cases d <;> cases l <;> cases t <;> rfl

theorem final_run (c : Config Q G) (t : ℕ) :
    let j := stage r r (le_refl r)
    Frames.run (next (lifted r m q₀)) (wrap r j c) t =
      (Frames.run (next m) c t).map (wrap r j) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    simp only [Frames.run,final_step]
    cases next m c with
    | none => rfl
    | some x => exact ih x

theorem lift_halts (c : Config Q G) (d : ℕ) (hd : d ≤ r) :
    (∃ t, Frames.run (next (lifted r m q₀)) (wrap r (stage r d hd) c) t = none) ↔
      ∃ t, Frames.run (next m) c t = none := by
  induction hd using Nat.decreasingInduction with
  | self =>
    apply exists_congr
    intro t
    rw [final_run]
    cases Frames.run (next m) c t <;> simp
  | of_succ d hd ih =>
    have hs : next (lifted r m q₀) (wrap r (stage r d (by omega)) c) =
        some (wrap r (stage r (d+1) hd) c) := by
      simp [lifted,next,wrap,stage,show d<r from hd,applyMove]
    rw [←ih]
    constructor
    · rintro ⟨t,h⟩
      cases t with
      | zero => contradiction
      | succ t => exact ⟨t,by simpa [Frames.run,hs] using h⟩
    · rintro ⟨t,h⟩
      exact ⟨t+1,by simpa [Frames.run,hs] using h⟩

theorem move_q (c : Config Q G) (q : Q) (a : G) (d : Move) :
    (applyMove m c q a d).q = q := by
  cases c with | mk l q a t => cases d <;> cases l <;> cases t <;> rfl

theorem increments (x y : Config (Stage r × Q) G)
    (h : clipped (lifted r m q₀) x = some y) :
    y.q.1.val = x.q.1.val ∨ y.q.1.val = x.q.1.val + 1 := by
  unfold clipped at h
  cases hn : next (lifted r m q₀) x with
  | none => simp [hn] at h
  | some z =>
    simp only [hn,Option.some_bind] at h
    split at h
    · obtain rfl := Option.some.inj h
      unfold next at hn
      simp only [lifted] at hn
      split at hn
      · obtain rfl := Option.some.inj hn
        right; rfl
      · cases he : m.act x.q.2 x.head with
        | none => simp [he] at hn
        | some a =>
          obtain ⟨q,b,d⟩ := a
          simp only [he,Option.map_some] at hn
          obtain rfl := Option.some.inj hn
          left; rw [move_q]
    · contradiction

theorem early (x : Config (Stage r × Q) G) (h : x.q.1.val < r) :
    ∃ y, clipped (lifted r m q₀) x = some y := by
  simp [clipped,next,lifted,h,applyMove,width]

theorem late (x : Config (Stage r × Q) G)
    (h : (lifted r m q₀).act x.q x.head = none) : x.q.1.val = r := by
  by_cases e : x.q.1.val < r
  · simp [lifted,e] at h
  · have hlt := x.q.1.isLt
    omega
end FCKey
#print axioms FCKey.lift_halts
#print axioms FCKey.increments
