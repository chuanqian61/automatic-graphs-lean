import GapDegree
import OutputGrowth

namespace Gap
open Machines OutputGrowth DegreePalette
variable {A : Type}

theorem uniform_degree_eq (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (k : Nat) :
    uniformDegree (within v e) k ↔ Degree v e k := by
  constructor
  · intro h x vx
    apply Classical.byContradiction
    intro hno
    have step (l : List (List A)) (lb : l.length ≤ k) : ∃ y, acc (within v e) (zipPad x y) ∧ y ∉ l := by
      apply Classical.byContradiction
      intro missing
      apply hno
      refine ⟨l,lb,fun y vy ey => ?_⟩
      exact Classical.byContradiction (fun hny => missing ⟨y,(within_zip _ _ _ _).mpr ⟨vx,vy,ey⟩,hny⟩)
    have build (n : Nat) (bn : n ≤ k+1) : ∃ l, witnesses (within v e) x l ∧ l.length = n := by
      induction n with
      | zero => exact ⟨[],⟨by simp,by simp⟩,rfl⟩
      | succ n ih =>
        obtain ⟨l,⟨nd,all⟩,le⟩ := ih (by omega)
        obtain ⟨y,hy,ny⟩ := step l (by omega)
        exact ⟨y::l,⟨List.nodup_cons.mpr ⟨ny,nd⟩,by
          intro z hz
          rcases List.mem_cons.mp hz with rfl|hh
          · exact hy
          · exact all z hh⟩,by simp [le]⟩
    obtain ⟨l,hl,len⟩ := build (k+1) (Nat.le_refl _)
    have := h x l hl; omega
  · intro h x ys hw
    let _ := a.eq
    cases ys with
    | nil => exact Nat.zero_le _
    | cons y ys =>
      have vx := ((within_zip _ _ _ _).mp (hw.2 y List.mem_cons_self)).1
      obtain ⟨l,b,all⟩ := h x vx
      apply Nat.le_trans _ b
      apply Checks.pigeonBound hw.1
      intro z hz
      obtain ⟨_,vz,ez⟩ := (within_zip _ _ _ _).mp (hw.2 z hz)
      exact all z vz ez

def degreeCap (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :=
  max 1 (a.values.length ^ capacity (within v e))

theorem sublinear_degree (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (hl : lengthPreserving (within v e)) (h : sublinear (within v e)) :
    Degree v e (degreeCap a v e) := by
  apply (uniform_degree_eq a v e _).mp
  rcases full_dichotomy (within v e) a hl with hu|⟨k,l,pos,H⟩
  · exact hu
  · obtain ⟨t,ht⟩ := h (k+l+1)
    obtain ⟨x,ys,hw,hx,hy⟩ := H t
    have hb : t ≤ l*t := Nat.le_mul_of_pos_left _ pos
    have bad := ht x ys hw (by omega)
    rw [hx,hy,Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.one_mul] at bad
    omega

theorem sublinear_colors (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (hs : Simple v e) (hl : lengthPreserving (within v e)) (h : sublinear (within v e)) :
    coverValid a v e (colors a v e (degreeCap a v e)) = true :=
  (degree_colors a v e _ hs (sublinear_degree a v e hl h)).2.1

#print axioms sublinear_colors
end Gap
