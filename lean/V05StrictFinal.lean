import ScopeEnd

namespace V05Strict
open Machines ScopeEnd

def lengthPreserving (e : DFA (PadPair Bool)) : Prop :=
  ∀ u w, acc e (zipPad u w) → u.length = w.length

theorem lengthPreserving_pad (d : DFA (Bool × Bool)) :
    lengthPreserving (NoPadding.rejectPads d) :=
  fun u w h => ((NoPadding.padded_accept d u w).mp h).1

def First : Prop :=
  ∃ (v : DFA Bool) (e : DFA (PadPair Bool)),
    simpleOn v e ∧ lengthPreserving e ∧ finiteColor v e ∧ ¬ regularColor v e

def Second : Prop :=
  ∃ (v : DFA Bool) (e : DFA (PadPair Bool)),
    simpleOn v e ∧ lengthPreserving e ∧ boundedCliques v e ∧ ¬ finiteColor v e

private theorem endless (c : Tape.Config Bool Bool) (n : Nat) :
    Frames.run (Tape.next forever) c n = some c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hstep : Tape.next forever c = some c := by cases c; rfl
    simpa [Frames.run,hstep] using ih

theorem witnessed : First ∧ Second := by
  constructor
  · let q := boolTable
    let g := boolTable
    refine ⟨_,_,compiled_simple q g forever,lengthPreserving_pad _,
      ⟨1,sameMachineTwoColor q g,tape_finite_color q g forever⟩,?_⟩
    intro hr
    obtain ⟨n,hn⟩ := (tape_regular_color_iff q g forever).mp hr
    rw [endless] at hn
    cases hn
  · let v := ShiftRaw.vertexMachine
    let e := NoPadding.rejectPads ShiftRaw.symCompiler
    refine ⟨v,e,shift_simple,lengthPreserving_pad _,
      (bcl_sigma_one boolTable v e).mpr ⟨2,?_⟩,?_⟩
    · simp [bclWitness,v,e,NoPadding.shift_has_two_not_three.2]
    · rintro ⟨k,f,hf⟩
      apply ShiftRaw.no_finite_vertex_colors (List.finRange (k+1)) finRange_mem (fun w => f w.val)
      intro x y h
      exact hf _ _ x.property y.property ((NoPadding.shift_pad_language _ _).mpr h)

theorem full_chain :
    (∀ (v : DFA Bool) (e : DFA (PadPair Bool)), regularColor v e → finiteColor v e) ∧
    (∀ (v : DFA Bool) (e : DFA (PadPair Bool)), finiteColor v e → boundedCliques v e) ∧
    First ∧ Second :=
  ⟨regular_mono_finite,finite_mono_bound,witnessed⟩

#print axioms full_chain
end V05Strict
