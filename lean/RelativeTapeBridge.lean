import FoldedTape

namespace RelativeTapeBridge

/-- Abstract relative-head tape actions. No finiteness or oracle operator is assumed. -/
inductive Cmd (G : Type) where
  | left | right | write (b : G)

structure Ops (T G : Type) where
  blank : G
  nth : T → Int → G
  left : T → T
  right : T → T
  write : T → G → T
  init : List G → T
  left_ok : ∀ t i, nth (left t) i = nth t (i-1)
  right_ok : ∀ t i, nth (right t) i = nth t (i+1)
  write_ok : ∀ t b i, nth (write t b) i = if i=0 then b else nth t i
  init_ok : ∀ w i, nth (init w) i = FoldedTape.inputRead blank w w.length i

variable {Q G T : Type}

def source (start : Q) (o : Ops T G) (m : Q → G → Option (Q × Cmd G)) :
    FoldedTape.Source Q G where
  start := start
  blank := o.blank
  act q g := (m q g).map fun (q',c) => match c with
    | .left => (q',g,.left)
    | .right => (q',g,.right)
    | .write b => (q',b,.stay)

def step (o : Ops T G) (m : Q → G → Option (Q × Cmd G)) (s : Q × T) : Option (Q × T) :=
  (m s.1 (o.nth s.2 0)).map fun (q,c) => (q,match c with
    | .left => o.left s.2
    | .right => o.right s.2
    | .write b => o.write s.2 b)

def expose (o : Ops T G) (s : Q × T) (i : Int) : FoldedTape.ZConfig Q G :=
  ⟨s.1,i,fun j => o.nth s.2 (j-i)⟩

def Rel (o : Ops T G) (s : Q × T) (z : FoldedTape.ZConfig Q G) : Prop :=
  ∃ i, z = expose o s i

theorem step_corresponds (start : Q) (o : Ops T G) (m : Q → G → Option (Q × Cmd G))
    (s : Q × T) (z : FoldedTape.ZConfig Q G) (hz : Rel o s z) :
    FoldedTape.OptionRel (Rel o) (step o m s) (FoldedTape.idealStep (source start o m) z) := by
  obtain ⟨i,rfl⟩ := hz
  unfold step FoldedTape.idealStep
  dsimp only [expose,source]
  rw [Int.sub_self]
  cases he : m s.1 (o.nth s.2 0) with
  | none => trivial
  | some v =>
    obtain ⟨q,c⟩ := v
    cases c with
    | left =>
      refine ⟨i-1,?_⟩
      dsimp [expose,FoldedTape.intMove]; congr 1
      funext j
      have h : j - (i-1)-1 = j-i := by omega
      by_cases e : j=i
      · subst j; simp [expose,o.left_ok,h]
      · simp [expose,o.left_ok,e,h]
    | right =>
      refine ⟨i+1,?_⟩
      dsimp [expose,FoldedTape.intMove]; congr 1
      funext j
      have h : j - (i+1)+1 = j-i := by omega
      by_cases e : j=i
      · subst j; simp [expose,o.right_ok,h]
      · simp [expose,o.right_ok,e,h]
    | write b =>
      refine ⟨i,?_⟩
      dsimp [expose,FoldedTape.intMove]; congr 1
      funext j
      by_cases e : j=i
      · subst j; simp [expose,o.write_ok]
      · have h : j-i ≠ 0 := by omega
        simp [expose,o.write_ok,e,h]

theorem run_corresponds (start : Q) (o : Ops T G) (m : Q → G → Option (Q × Cmd G))
    (s : Q × T) (z : FoldedTape.ZConfig Q G) (hz : Rel o s z) (n : Nat) :
    FoldedTape.OptionRel (Rel o) (Frames.run (step o m) s n)
      (Frames.run (FoldedTape.idealStep (source start o m)) z n) := by
  induction n generalizing s z with
  | zero => exact hz
  | succ n ih =>
    have hs := step_corresponds start o m s z hz
    cases he : step o m s <;> cases hf : FoldedTape.idealStep (source start o m) z <;>
      simp [he,hf,FoldedTape.OptionRel] at hs <;>
      simp [Frames.run,he,hf,FoldedTape.OptionRel]
    exact ih _ _ hs

theorem init_corresponds (start : Q) (o : Ops T G) (m : Q → G → Option (Q × Cmd G))
    (w : List G) :
    Rel o (start,o.init w) (FoldedTape.inputStart (source start o m) w) := by
  refine ⟨0,?_⟩
  dsimp [expose,FoldedTape.inputStart,source]; congr 1
  funext i
  simpa [expose,FoldedTape.inputStart,source] using (o.init_ok w i).symm

theorem relative_halts_iff (start : Q) (o : Ops T G) (m : Q → G → Option (Q × Cmd G))
    (w : List G) :
    (∃ n, Frames.run (step o m) (start,o.init w) n = none) ↔
    (∃ n, Frames.run (FoldedTape.idealStep (source start o m))
      (FoldedTape.inputStart (source start o m) w) n = none) := by
  apply exists_congr
  intro n
  have hr := run_corresponds start o m _ _ (init_corresponds start o m w) n
  cases ha : Frames.run (step o m) (start,o.init w) n <;>
    cases hb : Frames.run (FoldedTape.idealStep (source start o m))
      (FoldedTape.inputStart (source start o m) w) n <;>
    simp_all [FoldedTape.OptionRel]

#print axioms relative_halts_iff
end RelativeTapeBridge
