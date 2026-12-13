import StrongC2

namespace ExactC2
open A07Standard Machines FoldedTape NatCodec C2Fixed WireC2 PrimWire PrimC2
open FixedBlocks RawReduction SeededReductions SerializedReductions
open History RawHistory RawAssembly
set_option maxHeartbeats 900000

def HasStep (v : DFA Bool) (e : DFA (PadPair Bool)) : Prop :=
  ∃ x y, acc v x ∧ acc v y ∧ acc e (zipPad x y)

/-- Independent of any assumption that the seed has a logical successor. -/
theorem one_edge [DecidableEq A] (s : List A) (d : DFA (PadPair A)) :
    ∃ x y, RawEdge 2 s d x y := by
  let i : Row (List A) := ⟨s,0,s.length+3⟩
  let f : Row (List A) := ⟨s,s.length,s.length+3⟩
  have fi : fits List.length 2 i := by simp [i,fits]; omega
  have ff : fits List.length 2 f := by simp [f,fits]; omega
  let x := Word.mk 0 [i] f.size
  let y := Word.mk (0+i.size) [f] 0
  have h : Edge s (sourceRelation d) x y :=
    Edge.pack 0 0 i f [] [] rfl rfl rfl Across.nil
  refine ⟨EWord (concrete 2) x,EWord (concrete 2) y,
    (rawEdge_iff s d ..).mpr (Or.inl ⟨x,y,h,?_,?_,rfl,rfl⟩)⟩
  · intro r hr
    have : r=i := List.mem_singleton.mp hr
    subst r
    exact fi
  · intro r hr
    have : r=f := List.mem_singleton.mp hr
    subst r
    exact ff

theorem real_edge (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    HasStep (colorVertexFixed q g) (colorEdgeFixed q g m s) := by
  let _ := (TapePatterns.symbolAlphabet q g).eq
  obtain ⟨x,y,h⟩ := one_edge (Tape.encode s) (TapePatterns.stepDFA q g m)
  let c := binaryCode (coloredAlphabetFixed q g)
  exact ⟨encode c x,encode c y,(compiled_on_encoding ..).mpr rfl,
    (compiled_on_encoding ..).mpr rfl,(NoPadding.padded_accept ..).mpr
      ((compiled_same_length_edge ..).mpr h)⟩

def budget (v : DFA Bool) (e : DFA (PadPair Bool)) (m : Nat) : Prop :=
  ∃ ds, List.length ds ≤ m ∧ colorCover v e ds

def rectangles (a b : DFA (PadPair Bool)) (m : Nat) : Prop :=
  ∃ rs, List.length rs ≤ m ∧ recognizedSep a b rs

theorem need_two (v : DFA Bool) (e : DFA (PadPair Bool)) (hne : HasStep v e) (k : Nat)
    (h : budget v e k) : 2 ≤ k := by
  obtain ⟨x,y,hx,hy,he⟩ := hne
  obtain ⟨l,hl,hc,hi⟩ := h
  obtain ⟨a,ha,hu⟩ := hc x hx
  obtain ⟨b,hb,hw⟩ := hc y hy
  cases l with
  | nil => simp at ha
  | cons z l =>
    cases l with
    | nil =>
      have ha' := List.mem_singleton.mp ha
      have hb' := List.mem_singleton.mp hb
      subst a b
      exact False.elim (hi _ ha _ _ hx hy hu hw he)
    | cons _ _ => simp only [List.length_cons] at hl; omega

theorem dual_threshold (v : DFA Bool) (e : DFA (PadPair Bool)) (hne : HasStep v e)
    (hs : WirePromise.simple v e) (p : Prop)
    (hc : ∀ k, budget v e k ↔ p ∧ 2 ≤ k) (k : Nat) :
    (rectangles (eqDFA Machines.boolTable) (within v e) k ↔ p ∧ 2≤k) ∧
    (rectangles (within v e) (eqDFA Machines.boolTable) k ↔ p ∧ 2≤k) := by
  obtain ⟨x,_,hx,_⟩ := hne
  have hr (j) := edge_diag_exact Machines.boolTable v e j
    (fun x y hu hv he => (hs.2 x y hu hv he).2)
  refine ⟨(full_diag_budget Machines.boolTable v e k ⟨x,hx⟩).trans (hc k),?_⟩
  constructor
  · intro h
    obtain ⟨hp,hl⟩ := (hc _).mp ((hr k).mp h)
    refine ⟨hp,?_⟩
    apply Classical.byContradiction
    intro hh
    have hm : k=0 ∨ k=1 := by omega
    rcases hm with rfl|rfl <;> exact absurd hl (by decide)
  · rintro ⟨hp,hk⟩
    obtain ⟨rs,hl,hs⟩ := (hr 2).mpr ((hc _).mpr ⟨hp,by decide⟩)
    exact ⟨rs,Nat.le_trans hl hk,hs⟩

def revId (e : Flat) := PrimSerialize.encodePair (e,fromImage diagonalImage)
theorem revId_prim : Primrec revId :=
  PrimSerialize.encodePair_prim.comp (Primrec.id.pair (Primrec.const _))

def eqImage := deserializeDFA binaryPairs diagonalImage

theorem revId_correct (e : Flat) :
    natRS (revId e) ↔ ∃ k, rectangles (encE e) eqImage k := by
  change natRS (number (NatCodec.prod image image) (asImage e,diagonalImage)) ↔ _
  unfold natRS
  rw [number_correct]
  constructor
  · rintro ⟨_,_,h,rs,hs⟩
    cases h
    exact ⟨_,rs,Nat.le_refl _,hs⟩
  · rintro ⟨_,rs,_,hs⟩
    exact ⟨_,_,rfl,rs,hs⟩

def Goals (V : DFA Bool) (e : Flat) (p : Prop) : Prop :=
  ∃ g, interpretGraph (graphId V e) = some g ∧ HasStep (vertex g) (edge g) ∧
    ∀ k, (budget (vertex g) (edge g) k ↔ p ∧ 2≤k) ∧
      (rectangles eqImage (encE e) k ↔ p ∧ 2≤k) ∧
      (rectangles (encE e) eqImage k ↔ p ∧ 2≤k)

theorem goals (V : DFA Bool) (E : DFA (PadPair Bool)) (e : Flat) (p : Prop)
    (he : ∀ x y, acc (encE e) (zipPad x y) ↔ acc V x ∧ acc V y ∧ acc E (zipPad x y))
    (hne : HasStep V E) (hs : WirePromise.simple V E)
    (hp : p → StrongC2.two V e) (hc : p ↔ natRC (graphId V e)) : Goals V e p := by
  let g : GraphImage := ⟨serializeDFA Machines.boolTable V,asImage e⟩
  have hv (x) : acc (vertex g) x ↔ acc V x := serialize_recognizes _ _ _
  have hg : interpretGraph (graphId V e) = some g := graph_index_correct g
  have he' (x y) : acc (edge g) (zipPad x y) ↔ acc V x ∧ acc V y ∧ acc E (zipPad x y) :=
    he x y
  have hne' : HasStep (vertex g) (edge g) := by
    obtain ⟨x,y,hx,hy,he⟩ := hne
    exact ⟨x,y,(hv x).mpr hx,(hv y).mpr hy,(he' x y).mpr ⟨hx,hy,he⟩⟩
  have hcov (k) : budget (vertex g) (edge g) k ↔ p ∧ 2≤k := by
    constructor
    · intro h
      refine ⟨hc.mpr ⟨g,hg,?_⟩,need_two _ _ hne' k h⟩
      exact ⟨h.choose,h.choose_spec.2⟩
    · rintro ⟨h,hk⟩
      obtain ⟨g',hg',ds,hds,h'⟩ := hp h
      have hh := Option.some.inj (hg'.symm.trans hg)
      subst g'
      exact ⟨ds,hds.symm ▸ hk,h'⟩
  have hraw (k) : budget V E k ↔ p ∧ 2≤k := by
    rw [←hcov k]
    simp only [budget,colorCover,hv,he']
    exact ⟨fun ⟨ds,h,hc,hi⟩ => ⟨ds,h,hc,fun d hd x y hx hy dx dy h =>
      hi d hd x y hx hy dx dy h.2.2⟩,fun ⟨ds,h,hc,hi⟩ =>
      ⟨ds,h,hc,fun d hd x y hx hy dx dy h => hi d hd x y hx hy dx dy ⟨hx,hy,h⟩⟩⟩
  refine ⟨g,hg,hne',fun k => ⟨hcov k,?_⟩⟩
  simpa only [rectangles,recognizedSep,eqImage,diagonalImage,ScopeEnd.diagonalInput,
    serialize_recognizes,he,within_zip] using dual_threshold V E hne hs p hraw k

theorem using_seed (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    let a := TapePatterns.symbolAlphabet q g
    let e := tapeFlat q g m ((Tape.encode s).map (alphabetIndex a))
    StrongC2.Outputs (colorVertexFixed q g) e (PrimPaint.col (coloredAlphabetFixed q g)) (haltsAt m s) ∧
    Goals (colorVertexFixed q g) e (haltsAt m s) := by
  let a := TapePatterns.symbolAlphabet q g
  let V := colorVertexFixed q g
  let _ := a.eq
  have hh := edgeFlat_exact a (coloredAlphabetFixed q g) (TapePatterns.stepDFA q g m) V (Tape.encode s)
  have h := StrongC2.using_seed q g m s
  exact ⟨h,goals V (colorEdgeFixed q g m s) _ _ hh (real_edge q g m s) (fixedSimple q g m s)
    h.2.2.1 h.2.2.2.1⟩

attribute [local irreducible] StrongC2.Outputs Goals tapeFlat

def Joint (p : Nat → Prop) : Prop :=
  ∃ (V : DFA Bool) (f : Nat → Flat) (c : List Bool → Fin 2),
    Primrec f ∧ Primrec (fun x => (c x).val) ∧ ∀ n, StrongC2.Outputs V (f n) c (p n) ∧ Goals V (f n) (p n)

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
      Computable f ∧ Primrec (fun x => (c x).val) ∧ ∀ n, StrongC2.Outputs V (f n) c (p n) ∧ Goals V (f n) (p n) := by
  obtain ⟨g,hg,he⟩ := fixedInput_manyOne hp
  obtain ⟨V,f,c,hf,hc,h⟩ := simultaneous
  exact ⟨V,f ∘ g,c,hf.to_comp.comp hg,hc,fun n => (propext (he n)).symm ▸ h (g n)⟩

theorem toReverseRS : Reduces halts natRS := by
  obtain ⟨V,f,_,hf,_,h⟩ := simultaneous
  refine ⟨revId ∘ f,(revId_prim.comp hf).to_comp,?_⟩
  intro n
  have hh := (h n).2
  unfold Goals at hh
  obtain ⟨g,hg,_,hc⟩ := hh
  change halts n ↔ natRS (revId (f n))
  rw [revId_correct]
  exact ⟨fun he => ⟨2,(hc 2).2.2.mpr ⟨he,le_rfl⟩⟩,fun ⟨k,hk⟩ => ((hc k).2.2.mp hk).1⟩
#print axioms simultaneous
#print axioms every_RE
#print axioms toReverseRS

/-- Even with malformed or unused letters, the whole component of a vertex is within
    the effectively enumerated finite layer of that length. Edges are symmetric on the domain. -/
def finiteComponents (v : DFA Bool) (e : DFA (PadPair Bool)) : Prop :=
  ∀ u, ∃ l : List (List Bool), ∀ w,
    Relation.ReflTransGen (fun x y => acc v x ∧ acc v y ∧ acc e (zipPad x y)) u w → w ∈ l

theorem components (v : DFA Bool) (e : DFA (PadPair Bool)) (h : WirePromise.simple v e) :
    finiteComponents v e := by
  intro u
  refine ⟨Machines.words Machines.boolTable u.length,?_⟩
  intro w hw
  apply words_complete
  suffices hh : u.length = w.length from Nat.le_of_eq hh.symm
  induction hw with
  | refl => rfl
  | tail _ hy ih => exact ih.trans (h.2 _ _ hy.1 hy.2.1 hy.2.2).1

theorem ordinary_exact (v : DFA Bool) (e : DFA (PadPair Bool)) (hne : HasStep v e)
    (c : List Bool → Fin 2) (hc : properColor v e c) (k : Nat) :
    (∃ f : List Bool → Fin k, properColor v e f) ↔ 2 ≤ k := by
  constructor
  · rintro ⟨f,hf⟩
    obtain ⟨x,y,hx,hy,he⟩ := hne
    have hs := hf x y hx hy he
    by_contra h
    exact hs (Fin.ext (by omega))
  · intro hk
    refine ⟨fun t => Fin.castLE hk (c t),?_⟩
    intro x y hx hy he hxy
    exact hc x y hx hy he (Fin.ext (congrArg (@Fin.val k) hxy))

theorem decoded {V : DFA Bool} {e : Flat} {c : List Bool → Fin 2} {p : Prop}
    (h : StrongC2.Outputs V e c p ∧ Goals V e p) :
    ∃ g, interpretGraph (graphId V e) = some g ∧ WirePromise.simple (vertex g) (edge g) ∧
      properColor (vertex g) (edge g) c ∧ finiteComponents (vertex g) (edge g) ∧
      ∀ k, ((∃ f : List Bool → Fin k, properColor (vertex g) (edge g) f) ↔ 2 ≤ k) ∧
      (budget (vertex g) (edge g) k ↔ p ∧ 2≤k) ∧
      (rectangles eqImage (encE e) k ↔ p ∧ 2≤k) ∧
      (rectangles (encE e) eqImage k ↔ p ∧ 2≤k) := by
  rcases h with ⟨h,hh⟩
  unfold Goals at hh
  obtain ⟨g,hg,hg',hb⟩ := hh
  unfold StrongC2.Outputs at h
  obtain ⟨g',hg'',hs,hc⟩ := h.1
  have hh := Option.some.inj (hg''.symm.trans hg)
  subst g'
  exact ⟨g,hg,hs,hc,components _ _ hs,fun k => ⟨ordinary_exact _ _ hg' c hc k,hb k⟩⟩

#print axioms decoded
end ExactC2
