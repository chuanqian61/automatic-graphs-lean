import StandardHalting
import ClassificationAssembly
import Lean.Elab.Tactic.Omega

set_option maxHeartbeats 3000000

namespace FCFIN
open Nat.Partrec (Code)
open Encodable Denumerable
open A07Standard

def boundedAll (r : Nat × Nat × Nat → Bool) (e a n : Nat) : Bool :=
  Nat.rec true (fun b old => bif r (e,a,b) then old else false) n

theorem boundedAll_exact (r : Nat × Nat × Nat → Bool) (e a n : Nat) :
    boundedAll r e a n = true ↔ ∀ b < n, r (e,a,b) = true := by
  induction n with
  | zero => simp [boundedAll]
  | succ n ih =>
    change (bif r (e,a,n) then boundedAll r e a n else false) = true ↔ _
    cases h : r (e,a,n) with
    | false =>
      simp only [Bool.cond_false, Bool.false_eq_true, false_iff]
      exact fun p => Bool.noConfusion ((p n (by omega)).symm.trans h)
    | true =>
      simpa only [h,Bool.cond_true,ih] using (show
        (∀ b < n, r (e,a,b) = true) ↔ ∀ b < n+1, r (e,a,b) = true from by
          constructor
          · intro z b hb
            by_cases he : b = n
            · simpa [he] using h
            · exact z b (by omega)
          · intro z b hb
            exact z b (by omega))

theorem boundedAll_comp {r : Nat × Nat × Nat → Bool} (hr : Computable r) :
    Computable (fun p : Nat × Nat × Nat => boundedAll r p.1 p.2.1 p.2.2) := by
  let X := Nat × Nat × Nat
  have step : Computable (fun s : X × Nat × Bool =>
    bif r (s.1.1,s.1.2.1,s.2.1) then s.2.2 else false) :=
    Computable.cond (hr.comp ((Computable.fst.comp Computable.fst).pair
      ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
      (Computable.fst.comp Computable.snd))))
      (Computable.snd.comp Computable.snd) (Computable.const false)
  exact Computable.nat_rec (Computable.snd.comp Computable.snd) (Computable.const true) step.to₂

def scan (g : Nat → Bool) (fallback j : Nat) : Nat :=
  Nat.rec fallback (fun a v => bif g a then min a v else v) j

theorem scan_upper (g : Nat → Bool) (z j a : Nat) (ha : a < j) (hp : g a = true) :
    scan g z j ≤ a := by
  induction j with
  | zero => omega
  | succ j ih =>
    change (bif g j then min j (scan g z j) else scan g z j) ≤ a
    by_cases hj : a = j
    · subst j
      simp [hp]
    · have hh := ih (by omega)
      cases h : g j <;> simp [h]
      · exact hh
      · exact Or.inr hh

theorem scan_source (g : Nat → Bool) (z j : Nat) :
    scan g z j = z ∨ (scan g z j < j ∧ g (scan g z j) = true) := by
  induction j with
  | zero => exact Or.inl rfl
  | succ j ih =>
    change (bif g j then min j (scan g z j) else scan g z j) = z ∨ _
    rw [show scan g z (j+1) = (bif g j then min j (scan g z j) else scan g z j) from rfl]
    cases hg : g j
    · simp only [Bool.cond_false]
      exact ih.imp_right (fun h => ⟨by omega,h.2⟩)
    · simp only [Bool.cond_true]
      by_cases hh : j ≤ scan g z j
      · rw [min_eq_left hh]
        exact Or.inr ⟨by omega,hg⟩
      · rw [min_eq_right (by omega)]
        exact ih.imp_right (fun h => ⟨by omega,h.2⟩)

def output (r : Nat × Nat × Nat → Bool) (e s : Nat) : Nat :=
  scan (fun a => boundedAll r e a (s+1)) (s+1) (s+1)

theorem output_comp {r : Nat × Nat × Nat → Bool} (hr : Computable r) :
    Computable₂ (output r) := by
  have hs : Computable (fun p : Nat × Nat => p.2+1) :=
    Primrec.succ.to_comp.comp Computable.snd
  have step : Computable (fun p : (Nat × Nat) × Nat × Nat =>
    bif boundedAll r p.1.1 p.2.1 (p.1.2+1) then min p.2.1 p.2.2 else p.2.2) :=
    Computable.cond ((boundedAll_comp hr).comp
      ((Computable.fst.comp Computable.fst).pair
       ((Computable.fst.comp Computable.snd).pair (hs.comp Computable.fst))))
      (Primrec.nat_min.to_comp.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.snd))
      (Computable.snd.comp Computable.snd)
  exact (Computable.nat_rec hs hs step.to₂).to₂

theorem uniform_counterexamples (p : Nat → Nat → Prop) (h : ∀ a, ∃ b, p a b) (K : Nat) :
    ∃ s, ∀ a ≤ K, ∃ b ≤ s, p a b := by
  induction K with
  | zero =>
    obtain ⟨b,hb⟩ := h 0
    exact ⟨b,fun a ha => ⟨b,le_rfl,(Nat.le_zero.mp ha).symm ▸ hb⟩⟩
  | succ K ih =>
    obtain ⟨s,hs⟩ := ih
    obtain ⟨b,hb⟩ := h (K+1)
    refine ⟨max s b,?_⟩
    intro a ha
    by_cases hl : a ≤ K
    · obtain ⟨b',hb',hp⟩ := hs a hl
      exact ⟨b',le_trans hb' (le_max_left ..),hp⟩
    · have ha' : a = K+1 := by omega
      exact ⟨b,le_max_right ..,ha'.symm ▸ hb⟩

theorem output_bounded (r : Nat × Nat × Nat → Bool) (e : Nat) :
    (∃ K, ∀ s, output r e s ≤ K) ↔ ∃ a, ∀ b, r (e,a,b) = true := by
  constructor
  · rintro ⟨K,hK⟩
    by_contra! hh
    obtain ⟨s,hs⟩ := uniform_counterexamples (fun a b => r (e,a,b) ≠ true) hh K
    let z := max K s
    have hzz := scan_source (fun a => boundedAll r e a (z+1)) (z+1) (z+1)
    change output r e z = z+1 ∨
      (output r e z < z+1 ∧ boundedAll r e (output r e z) (z+1) = true) at hzz
    rcases hzz with h|h
    · have lk : K ≤ z := le_max_left ..; have hh := hK z; omega
    · obtain ⟨b,hb,hnb⟩ := hs _ (hK z)
      apply hnb
      exact (boundedAll_exact ..).mp h.2 b (by
        have hz : s ≤ z := le_max_right ..
        omega)
  · rintro ⟨a,ha⟩
    refine ⟨a,?_⟩
    intro s
    by_cases h : a < s+1
    · exact scan_upper _ _ _ _ h ((boundedAll_exact ..).mpr (fun b _ => ha b))
    · have hh := scan_source (fun a => boundedAll r e a (s+1)) (s+1) (s+1)
      unfold output
      rcases hh with he|he <;> omega

def W (e x : Nat) : Prop :=
  ∃ s, x ∈ Code.eval (ofNat Code e) s

def FIN (e : Nat) : Prop := ∃ K, ∀ x, W e x → x ≤ K

theorem fin_hard {p : Nat → Prop} (hp : SigmaTwo p) : Reduces p FIN := by
  obtain ⟨r,hr,hchar⟩ := hp
  have hc := (output_comp hr).partrec
  have hp2 : Partrec (fun n : Nat => Part.some (output r n.unpair.1 n.unpair.2)) :=
    hc.comp (Primrec.unpair.to_comp)
  obtain ⟨c,hc⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp2)
  let f (e : Nat) := encode (Code.curry c e)
  refine ⟨f,Computable.encode.comp ((Code.curry_prim.comp (Primrec.const c) Primrec.id).to_comp),?_⟩
  intro e
  rw [hchar e,← output_bounded]
  have eq (s : Nat) : Code.eval (ofNat Code (f e)) s = Part.some (output r e s) := by
    simp [f,Code.eval_curry,hc]
  constructor
  · rintro ⟨K,hK⟩
    exact ⟨K,fun x ⟨s,hs⟩ => (by rw [eq,Part.mem_some_iff] at hs; simpa [hs] using hK s)⟩
  · rintro ⟨K,hK⟩
    exact ⟨K,fun s => hK _ ⟨s,by rw [eq]; simp⟩⟩


def test (p : Nat × Nat × Nat) : Bool :=
  (Code.evaln p.2.2.unpair.1 (ofNat Code p.1) p.2.2.unpair.2).elim true (fun x => decide (x ≤ p.2.1))

theorem test_prim : Primrec test := by
  have hp : Primrec (fun p : Nat × Nat × Nat => p.2.2.unpair) :=
    Primrec.unpair.comp (Primrec.snd.comp Primrec.snd)
  have he : Primrec (fun p : Nat × Nat × Nat =>
      Code.evaln p.2.2.unpair.1 (ofNat Code p.1) p.2.2.unpair.2) :=
    Code.evaln_prim.comp
      (((Primrec.fst.comp hp).pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.snd.comp hp))
  have h := Primrec.option_casesOn he (Primrec.const true)
    (Primrec.nat_le.comp Primrec.snd (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).to₂
  exact h.of_eq (fun p => by unfold test; cases Code.evaln _ _ _ <;> rfl)

theorem fin_upper : SigmaTwo FIN := by
  refine ⟨test,test_prim.to_comp,?_⟩
  intro e
  constructor
  · rintro ⟨K,hK⟩
    refine ⟨K,?_⟩
    intro n
    cases he : Code.evaln n.unpair.1 (ofNat Code e) n.unpair.2 with
    | none => simp [test,he]
    | some x =>
      have hp := hK x ⟨n.unpair.2,Code.evaln_sound he⟩
      simp [test,he,hp]
  · rintro ⟨K,hK⟩
    refine ⟨K,?_⟩
    rintro x ⟨s,hs⟩
    obtain ⟨k,he⟩ := Code.evaln_complete.mp hs
    rw [Option.mem_def] at he
    have hp := hK (Nat.pair k s)
    simpa [test,Nat.unpair_pair,he] using hp

theorem fin_complete : SigmaTwo FIN ∧ ∀ p, SigmaTwo p → Reduces p FIN :=
  ⟨fin_upper, fun _ => fin_hard⟩

#print axioms fin_complete
end FCFIN
