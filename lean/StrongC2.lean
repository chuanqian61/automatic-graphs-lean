import StandardC2
import PrimPaint

namespace StrongC2
open A07Standard Machines FoldedTape NatCodec C2Fixed WireC2 PrimWire PrimC2
open FixedBlocks RawReduction SeededReductions SerializedReductions
set_option maxHeartbeats 900000

def two (V : DFA Bool) (e : Flat) : Prop :=
  ∃ p, interpretGraph (graphId V e) = some p ∧
    ∃ ds : List (DFA Bool), ds.length=2 ∧ colorCover (vertex p) (edge p) ds

def fixedRS (e : Flat) : Prop :=
  interpret (NatCodec.prod image image) (sepId e) = some (diagonalImage,asImage e) ∧
  (∀ x y, acc (deserializeDFA binaryPairs diagonalImage) (zipPad x y) ↔ x=y) ∧
  ∀ x, ¬ acc (encE e) (zipPad x x)

theorem two_of_family (V : DFA Bool) (E : DFA (Bool × Bool)) (e : Flat)
    (he : ∀ u v, acc (encE e) (zipPad u v) ↔ acc V u ∧ acc V v ∧
      acc (NoPadding.rejectPads E) (zipPad u v))
    (h : RegularFamily V E 2) : two V e := by
  obtain ⟨f,hc,hi⟩ := h
  let g : GraphImage := ⟨serializeDFA Machines.boolTable V,asImage e⟩
  have hv (x) : acc (vertex g) x ↔ acc V x := serialize_recognizes _ _ _
  let l := List.ofFn fun i : Fin 2 => f i.val
  refine ⟨g,graph_index_correct g,l,by simp [l],?_,?_⟩
  · intro u hu
    obtain ⟨i,h,ha⟩ := hc u ((hv u).mp hu)
    exact ⟨f i,List.mem_ofFn.mpr ⟨⟨i,h⟩,rfl⟩,ha⟩
  · intro d hd u w _ _ ha hb hE
    obtain ⟨i,heq⟩ := List.mem_ofFn.mp hd
    subst d
    obtain ⟨hu,hw,hed⟩ := (he u w).mp hE
    exact hi i i.isLt u w hu hw ha hb ((NoPadding.padded_accept _ _ _).mp hed)

theorem exactRS (V : DFA Bool) (E : DFA (PadPair Bool)) (e : Flat)
    (he : ∀ u v, acc (encE e) (zipPad u v) ↔ acc V u ∧ acc V v ∧ acc E (zipPad u v))
    (hs : WirePromise.simple V E) : fixedRS e := by
  refine ⟨number_correct _ (diagonalImage,asImage e),?_,?_⟩
  · intro x y
    exact (serialize_recognizes ..).trans (eqDFA_zip ..)
  · intro x hx
    obtain ⟨hv,_,hh⟩ := (he x x).mp hx
    exact hs.1 x hv hh

theorem positive (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (h : haltsAt m s) : RegularFamily (colorVertexFixed q g) (colorBareFixed q g m s) 2 := by
  rw [seedTerminates] at h
  obtain ⟨t,ht⟩ := h
  unfold colorVertexFixed colorBareFixed
  rw [binary_regular_family]
  let _ := (TapePatterns.symbolAlphabet q g).eq
  exact positive_regular _ (source_functional q g m)
    (terminalDFA (TapePatterns.symbolAlphabet q g) (TapePatterns.stepDFA q g m))
    (terminalDFA_correct _ _) t ((terminating_iff q g m s t).mpr ht)

def Outputs (V : DFA Bool) (e : Flat) (c : List Bool → Fin 2) (p : Prop) :=
  promise (graphId V e) c ∧ fixedRS e ∧
  (p → two V e) ∧ (p ↔ natRC (graphId V e)) ∧ (p ↔ natRS (sepId e))

theorem using_seed (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    let a := TapePatterns.symbolAlphabet q g
    let e := tapeFlat q g m ((Tape.encode s).map (alphabetIndex a))
    Outputs (colorVertexFixed q g) e (PrimPaint.col (coloredAlphabetFixed q g)) (haltsAt m s) := by
  let a := TapePatterns.symbolAlphabet q g
  let V := colorVertexFixed q g
  have hne : ∃ w, acc V w :=
    ⟨encode (binaryCode (coloredAlphabetFixed q g)) [],(compiled_on_encoding ..).mpr rfl⟩
  let _ := a.eq
  have hh := edgeFlat_exact a (coloredAlphabetFixed q g) (TapePatterns.stepDFA q g m) V (Tape.encode s)
  have h := transport V (colorEdgeFixed q g m s) _ hne hh
    _ (PrimPaint.paint_proper_binary q g m s) (fixedSimple q g m s)
  exact ⟨h.1,exactRS _ _ _ hh (fixedSimple q g m s),
    fun hp => two_of_family _ _ _ hh (positive q g m s hp),
    ((rc_seedFixed ..).symm.trans h.2.1.symm), ((rc_seedFixed ..).symm.trans h.2.2.symm)⟩

attribute [local irreducible] Outputs tapeFlat

def Joint (p : Nat → Prop) : Prop :=
  ∃ (V : DFA Bool) (f : Nat → Flat) (c : List Bool → Fin 2),
    Primrec f ∧ Primrec (fun x => (c x).val) ∧ ∀ n, Outputs V (f n) c (p n)

theorem using_tape (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (s : Nat → Tape.Config Q G)
    (hs : Primrec (fun n => (Tape.encode (s n)).map (alphabetIndex (TapePatterns.symbolAlphabet q g)))) :
    Joint (fun n => SeededReductions.haltsAt m (s n)) :=
  ⟨colorVertexFixed q g,_,PrimPaint.col (coloredAlphabetFixed q g),(tapeFlat_prim q g m).comp hs,
    PrimPaint.binaryPaint_prim _,fun n => using_seed q g m (s n)⟩

theorem Joint.congr {p q : Nat → Prop} (hp : Joint p) (h : ∀ n, p n ↔ q n) : Joint q :=
  (funext (fun n => propext (h n)) : p=q) ▸ hp

open WireInput
theorem simultaneous : Joint halts := by
  obtain ⟨Q,hQ,m,hm⟩ := universal_finite_source
  letI := hQ
  let q := fixedState (witnessTable Q)
  let g := NativeInput.finiteCell (witnessTable TapeAlphabet)
  let a := TapePatterns.symbolAlphabet q g
  have h := using_tape q g (folded m) (fun n => directInput m (inWord n))
    (inputCodes_prim a m)
  exact h.congr (fun n => (direct_halting_iff m (inWord n)).trans (hm n))

theorem every_RE (p : Nat → Prop) (hp : REPred p) :
    ∃ (V : DFA Bool) (f : Nat → Flat) (c : List Bool → Fin 2),
      Computable f ∧ Primrec (fun x => (c x).val) ∧ ∀ n, Outputs V (f n) c (p n) := by
  obtain ⟨g,hg,he⟩ := fixedInput_manyOne hp
  obtain ⟨V,f,c,hf,hc,h⟩ := simultaneous
  exact ⟨V,f ∘ g,c,hf.to_comp.comp hg,hc,fun n => (propext (he n)).symm ▸ h (g n)⟩
#print axioms simultaneous
#print axioms every_RE
end StrongC2
