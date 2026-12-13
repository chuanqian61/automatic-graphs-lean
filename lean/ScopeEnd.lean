import GraphFiniteness
import NoPadding
import RawReduction

namespace ScopeEnd
open Machines FixedBlocks

theorem family_iff (v : DFA A) (e : DFA (A × A)) :
    (∃ n, RegularFamily v e n) ↔ regularColor v (NoPadding.rejectPads e) := by
  constructor
  · rintro ⟨n,f,hc,hi⟩
    let l := List.ofFn fun i : Fin n => f i.val
    refine ⟨l,?_,?_⟩
    · intro u hu
      obtain ⟨i,h,ha⟩ := hc u hu
      exact ⟨f i,List.mem_ofFn.mpr ⟨⟨i,h⟩,rfl⟩,ha⟩
    · intro d hd u w hu hw ha hb he
      obtain ⟨i,heq⟩ := List.mem_ofFn.mp hd
      subst d
      exact hi i i.isLt u w hu hw ha hb ((NoPadding.padded_accept _ _ _).mp he)
  · rintro ⟨l,hc,hi⟩
    let f := fun i => l.getD i (universal A)
    have atIndex (i : Nat) (hi : i < l.length) : f i = l[i] := by
      simp [f,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
    refine ⟨l.length,f,?_,?_⟩
    · intro u hu
      obtain ⟨d,hd,ha⟩ := hc u hu
      obtain ⟨i,hi,heq⟩ := List.mem_iff_getElem.mp hd
      exact ⟨i,hi,by rw [atIndex i hi,heq]; exact ha⟩
    · intro i h u w hu hw ha hb he
      rw [atIndex i h] at ha hb
      exact hi _ (List.getElem_mem h) u w hu hw ha hb ((NoPadding.padded_accept _ _ _).mpr he)

def compiledEdge (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : DFA (PadPair Bool) :=
  NoPadding.rejectPads (RawReduction.tapeBinary q g m)

theorem tape_regular_color_iff (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    regularColor (RawReduction.tapeBinaryVertex q g) (compiledEdge q g m) ↔ RawReduction.halts m :=
  (family_iff _ _).symm.trans (RawReduction.tape_binary_finite_iff q g m).symm

def sameMachineTwoColor (q : Table Q) (g : Table G) (w : List Bool) : Fin 2 :=
  ⟨RawReduction.binaryOrdinary q g w,RawReduction.binaryOrdinary_two q g w⟩

theorem tape_finite_color (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    properColor (RawReduction.tapeBinaryVertex q g) (compiledEdge q g m) (sameMachineTwoColor q g) := by
  intro u w hu hw he heq
  exact RawReduction.binaryOrdinary_proper q g m u w hu hw
    ((NoPadding.padded_accept _ _ _).mp he) (congrArg Fin.val heq)

def forever : Tape.Machine Bool Bool :=
  ⟨false,false,fun q g => some (q,g,.stay)⟩

private theorem forever_step (c : Tape.Config Bool Bool) :
    Tape.next forever c = some c := by cases c; rfl

private theorem forever_run (c : Tape.Config Bool Bool) (n : Nat) :
    Frames.run (Tape.next forever) c n = some c := by
  induction n with
  | zero => rfl
  | succ n ih => simpa [Frames.run,forever_step] using ih

theorem first_strict :
    ∃ (v : DFA Bool) (e : DFA (PadPair Bool)), finiteColor v e ∧ ¬ regularColor v e := by
  let q := boolTable
  let g := boolTable
  refine ⟨RawReduction.tapeBinaryVertex q g,compiledEdge q g forever,
    ⟨1,sameMachineTwoColor q g,tape_finite_color q g forever⟩,?_⟩
  intro hr
  obtain ⟨n,hn⟩ := (tape_regular_color_iff q g forever).mp hr
  rw [forever_run] at hn
  cases hn

theorem second_strict :
    ∃ (v : DFA Bool) (e : DFA (PadPair Bool)), boundedCliques v e ∧ ¬ finiteColor v e := by
  let v := ShiftRaw.vertexMachine
  let e := NoPadding.rejectPads ShiftRaw.symCompiler
  refine ⟨v,e,(bcl_sigma_one boolTable v e).mpr ⟨2,?_⟩,?_⟩
  · simp [bclWitness,v,e,NoPadding.shift_has_two_not_three.2]
  · rintro ⟨k,f,hf⟩
    apply ShiftRaw.no_finite_vertex_colors (List.finRange (k+1)) finRange_mem
      (fun w => f w.val)
    intro x y h
    exact hf _ _ x.property y.property ((NoPadding.shift_pad_language _ _).mpr h)

theorem strict_chain :
    (∀ (v : DFA Bool) (e : DFA (PadPair Bool)), regularColor v e → finiteColor v e) ∧
    (∀ (v : DFA Bool) (e : DFA (PadPair Bool)), finiteColor v e → boundedCliques v e) ∧
    (∃ (v : DFA Bool) (e : DFA (PadPair Bool)), finiteColor v e ∧ ¬ regularColor v e) ∧
    (∃ (v : DFA Bool) (e : DFA (PadPair Bool)), boundedCliques v e ∧ ¬ finiteColor v e) :=
  ⟨regular_mono_finite,finite_mono_bound,first_strict,second_strict⟩

def simpleOn (v : DFA A) (e : DFA (PadPair A)) : Prop :=
  (∀ x, acc v x → ¬acc e (zipPad x x)) ∧
  (∀ x y, acc v x → acc v y → (acc e (zipPad x y) ↔ acc e (zipPad y x)))

theorem compiled_simple (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    simpleOn (RawReduction.tapeBinaryVertex q g) (compiledEdge q g m) := by
  constructor
  · intro x hx he
    exact RawReduction.binary_tape_no_loops q g m hx ((NoPadding.padded_accept _ _ _).mp he)
  · intro x y hx hy
    unfold compiledEdge
    rw [NoPadding.padded_accept,NoPadding.padded_accept]
    exact RawReduction.binary_tape_symm q g m hx hy

theorem shift_simple :
    simpleOn ShiftRaw.vertexMachine (NoPadding.rejectPads ShiftRaw.symCompiler) := by
  constructor
  · intro x _ e
    have h := (NoPadding.shift_pad_language _ _).mp e
    exact ShiftRaw.triangle_free h h h
  · intro x y _ _
    rw [NoPadding.shift_pad_language,NoPadding.shift_pad_language]
    exact or_comm

theorem simple_strict_chain :
    (∀ (v : DFA Bool) (e : DFA (PadPair Bool)), regularColor v e → finiteColor v e) ∧
    (∀ (v : DFA Bool) (e : DFA (PadPair Bool)), finiteColor v e → boundedCliques v e) ∧
    (∃ (v : DFA Bool) (e : DFA (PadPair Bool)), simpleOn v e ∧ finiteColor v e ∧ ¬ regularColor v e) ∧
    (∃ (v : DFA Bool) (e : DFA (PadPair Bool)), simpleOn v e ∧ boundedCliques v e ∧ ¬ finiteColor v e) := by
  refine ⟨regular_mono_finite,finite_mono_bound,?_,?_⟩
  · let q := boolTable
    let g := boolTable
    refine ⟨_,_,compiled_simple q g forever,
      ⟨1,sameMachineTwoColor q g,tape_finite_color q g forever⟩,?_⟩
    intro hr
    obtain ⟨n,hn⟩ := (tape_regular_color_iff q g forever).mp hr
    rw [forever_run] at hn
    cases hn
  · let v := ShiftRaw.vertexMachine
    let e := NoPadding.rejectPads ShiftRaw.symCompiler
    refine ⟨v,e,shift_simple,(bcl_sigma_one boolTable v e).mpr ⟨2,?_⟩,?_⟩
    · simp [bclWitness,v,e,NoPadding.shift_has_two_not_three.2]
    · rintro ⟨k,f,hf⟩
      apply ShiftRaw.no_finite_vertex_colors (List.finRange (k+1)) finRange_mem
        (fun w => f w.val)
      intro x y h
      exact hf _ _ x.property y.property ((NoPadding.shift_pad_language _ _).mpr h)

#print axioms simple_strict_chain

/-- A fixed equality relation is the positive input.  The other input
    is the concrete compiled edge language, restricted only to its vertex domain. -/
def diagonalInput : DFA (PadPair Bool) := eqDFA boolTable

def relationInput (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : DFA (PadPair Bool) :=
  within (RawReduction.tapeBinaryVertex q g) (compiledEdge q g m)

theorem compiled_vertex_nonempty (q : Table Q) (g : Table G) :
    ∃ w, acc (RawReduction.tapeBinaryVertex q g) w := by
  refine ⟨[],?_⟩
  unfold RawReduction.tapeBinaryVertex
  change acc (binaryD (RawReduction.tapeAlphabet q g) (RawReduction.allVertices 1))
    (encode (binaryCode (RawReduction.tapeAlphabet q g)) []) 
  apply (compiled_on_encoding ..).mpr
  rfl

theorem tape_diagonal_iff (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    (∃ rs : List (DFA Bool × DFA Bool), recognizedSep diagonalInput (relationInput q g m) rs) ↔
    RawReduction.halts m := by
  rw [← tape_regular_color_iff q g m]
  constructor
  · rintro ⟨rs,hr⟩
    obtain ⟨ds,_,hd⟩ := (full_diag_budget boolTable
      (RawReduction.tapeBinaryVertex q g) (compiledEdge q g m) rs.length
      (compiled_vertex_nonempty q g)).mp ⟨rs,Nat.le_refl _,hr⟩
    exact ⟨ds,hd⟩
  · rintro ⟨ds,hd⟩
    obtain ⟨rs,_,hr⟩ := (full_diag_budget boolTable
      (RawReduction.tapeBinaryVertex q g) (compiledEdge q g m) ds.length
      (compiled_vertex_nonempty q g)).mpr ⟨ds,Nat.le_refl _,hd⟩
    exact ⟨rs,hr⟩

#print axioms tape_diagonal_iff
#print axioms tape_regular_color_iff
#print axioms tape_finite_color
#print axioms strict_chain
end ScopeEnd
