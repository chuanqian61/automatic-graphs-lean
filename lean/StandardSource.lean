import StandardTM0
import RelativeTapeBridge
import RestrictedSource

namespace A07Standard

open Turing
open RelativeTapeBridge (Ops Cmd)

def tapeOps (Γ : Type) [Inhabited Γ] : Ops (Turing.Tape Γ) Γ where
  blank := default
  nth := Turing.Tape.nth
  left t := t.move .left
  right t := t.move .right
  write t b := t.write b
  init := Turing.Tape.mk₁
  left_ok := Turing.Tape.move_left_nth
  right_ok := Turing.Tape.move_right_nth
  write_ok t b i := Turing.Tape.write_nth b t
  init_ok w i := by
    cases i with
    | ofNat n =>
      have hr : (Turing.Tape.mk₁ w).nth (n : Int) = w.getI n := by
        simp [Turing.Tape.mk₁,Turing.Tape.mk₂]
      change (Turing.Tape.mk₁ w).nth (n : Int) = FoldedTape.inputRead default w w.length (n:Int)
      rw [hr,List.getI_eq_iget_getElem?]
      by_cases h : n < w.length
      · simp [FoldedTape.inputRead,h,List.getElem?_eq_getElem h]
      · simp [FoldedTape.inputRead,h,List.getElem?_eq_none (Nat.le_of_not_gt h)]
    | negSucc n =>
      have hn : ¬0 ≤ Int.negSucc n := by omega
      simp [FoldedTape.inputRead,hn,Turing.Tape.mk₁,Turing.Tape.mk₂,Turing.Tape.nth]

def command {Γ : Type} : Turing.TM0.Stmt Γ → Cmd Γ
  | .move .left => .left
  | .move .right => .right
  | .write b => .write b

def relMachine {Γ Λ : Type} [Inhabited Λ] (m : Turing.TM0.Machine Γ Λ) :
    Λ → Γ → Option (Λ × Cmd Γ) :=
  fun q g => (m q g).map fun (q',c) => (q',command c)

def asSource {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (m : Turing.TM0.Machine Γ Λ) :
    FoldedTape.Source Λ Γ :=
  RelativeTapeBridge.source default (tapeOps Γ) (relMachine m)

def confPair {Γ Λ : Type} [Inhabited Γ] (s : Turing.TM0.Cfg Γ Λ) :=
  (s.q,s.Tape)

theorem step_pair {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (m : Turing.TM0.Machine Γ Λ)
    (s : Turing.TM0.Cfg Γ Λ) :
    (Turing.TM0.step m s).map confPair =
    RelativeTapeBridge.step (tapeOps Γ) (relMachine m) (confPair s) := by
  obtain ⟨q,t⟩ := s
  unfold Turing.TM0.step RelativeTapeBridge.step confPair relMachine
  dsimp only [tapeOps,Turing.Tape.nth_zero]
  cases h : m q t.head with
  | none => rfl
  | some z =>
    obtain ⟨p,d⟩ := z
    cases d with
    | write b => rfl
    | move u => cases u <;> rfl

theorem run_pair {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ] (m : Turing.TM0.Machine Γ Λ)
    (s : Turing.TM0.Cfg Γ Λ) (n : Nat) :
    (Frames.run (Turing.TM0.step m) s n).map confPair =
    Frames.run (RelativeTapeBridge.step (tapeOps Γ) (relMachine m)) (confPair s) n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h := step_pair m s
    cases hs : Turing.TM0.step m s with
    | none => simp [Frames.run,hs,←h]
    | some s' => simpa [Frames.run,hs,←h] using ih s'

private theorem reaches_iff_run {X : Type} (f : X → Option X) {a b : X} :
    Turing.Reaches f a b ↔ ∃ n, Frames.run f a n = some b := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0,rfl⟩
    | @tail x y _ hxy ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,?_⟩
      rw [FoldedTape.run_add,hn]
      simpa [Frames.run] using hxy
  · rintro ⟨n,hn⟩
    induction n generalizing a with
    | zero =>
      simp only [Frames.run,Option.some.injEq] at hn
      subst b
      exact .refl
    | succ n ih =>
      cases ha : f a with
      | none => simp [Frames.run,ha] at hn
      | some next =>
        have hh := ih (a := next) (by simpa [Frames.run,ha] using hn)
        have hs : Turing.Reaches f a next := Relation.ReflTransGen.single (r := fun a b => b ∈ f a) ha
        exact hs.trans hh

private theorem runNone_iff {X : Type} (f : X → Option X) (a : X) :
    (∃ n, Frames.run f a n = none) ↔ ∃ b, Turing.Reaches f a b ∧ f b = none := by
  constructor
  · rintro ⟨n,h⟩
    induction n generalizing a with
    | zero => simp [Frames.run] at h
    | succ n ih =>
      cases he : f a with
      | none => exact ⟨a,.refl,he⟩
      | some a' =>
        obtain ⟨b,hr,hb⟩ := ih a' (by simpa [Frames.run,he] using h)
        have hs : Turing.Reaches f a a' := Relation.ReflTransGen.single (r := fun a b => b ∈ f a) he
        exact ⟨b,hs.trans hr,hb⟩
  · rintro ⟨b,hr,hb⟩
    obtain ⟨n,hn⟩ := (reaches_iff_run _).mp hr
    exact ⟨n+1,by rw [FoldedTape.run_add,hn]; simp [Frames.run,hb]⟩

theorem source_halts_iff {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (m : Turing.TM0.Machine Γ Λ) (w : List Γ) :
    (∃ n, Frames.run (FoldedTape.idealStep (asSource m))
      (FoldedTape.inputStart (asSource m) w) n = none) ↔
    (Turing.TM0.eval m w).Dom := by
  unfold asSource
  rw [← RelativeTapeBridge.relative_halts_iff default (tapeOps Γ) (relMachine m) w]
  have hr (n : Nat) :
      Frames.run (RelativeTapeBridge.step (tapeOps Γ) (relMachine m)) (confPair (Turing.TM0.init w)) n = none ↔
      Frames.run (Turing.TM0.step m) (Turing.TM0.init w) n = none := by
    rw [← run_pair m (Turing.TM0.init w) n]
    cases Frames.run (Turing.TM0.step m) (Turing.TM0.init w) n <;> simp
  change (∃ n, Frames.run (RelativeTapeBridge.step (tapeOps Γ) (relMachine m))
    (confPair (Turing.TM0.init w)) n = none) ↔ _
  rw [exists_congr hr,runNone_iff]
  change _ ↔ (Turing.eval (Turing.TM0.step m) (Turing.TM0.init w)).Dom
  rw [Part.dom_iff_mem]
  simp only [Turing.mem_eval]

private theorem asSource_supported {Γ Λ : Type} [Inhabited Γ] [Inhabited Λ]
    (m : Turing.TM0.Machine Γ Λ) {S : Set Λ} (h : Turing.TM0.Supports m S) :
    FoldedTape.ClosedSupport (asSource m) S := by
  refine ⟨h.1,?_⟩
  intro q g p a d hq he
  cases hx : m q g with
  | none => simp [asSource,RelativeTapeBridge.source,relMachine,hx] at he
  | some z =>
    obtain ⟨p',cmd⟩ := z
    have hEq : p'=p := by
      cases cmd with
      | write b =>
        simp [asSource,RelativeTapeBridge.source,relMachine,hx,command] at he
        exact he.1
      | move c =>
        cases c <;> simp [asSource,RelativeTapeBridge.source,relMachine,hx,command] at he <;> exact he.1
    subst p'
    exact h.2 hx hq

theorem universal_finite_source : ∃ (Q : Type) (_ : Fintype Q)
    (m : FoldedTape.Source Q TapeAlphabet), ∀ n,
    (∃ k, Frames.run (FoldedTape.idealStep m) (FoldedTape.inputStart m (inWord n)) k = none)
    ↔ A07Standard.halts n := by
  classical
  obtain ⟨U,hU⟩ := universal_supported_TM0
  letI := U.labelInit
  let Q := {q : U.labels // q ∈ U.support}
  let m := FoldedTape.restrictSource (asSource U.machine) (asSource_supported U.machine U.closed)
  refine ⟨Q,inferInstance,m,?_⟩
  intro n
  rw [FoldedTape.restrict_halts_iff]
  exact (source_halts_iff ..).trans (hU n)

#print axioms universal_finite_source
end A07Standard
