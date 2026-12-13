import PrimC2
import WirePromise

namespace WireC2
open Machines FixedBlocks PrimWire SerializedReductions PrimC2 C2Fixed SeededReductions
open RawReduction RawAssembly RawScanners
set_option maxHeartbeats 1400000

def graphId (V : DFA Bool) (e : Flat) :=
  PrimSerialize.encodePair (fromImage (serializeDFA Machines.boolTable V), e)

def sepId (e : Flat) := PrimSerialize.encodePair (fromImage diagonalImage, e)

theorem graphId_prim (V : DFA Bool) : Primrec (graphId V) :=
  PrimSerialize.encodePair_prim.comp ((Primrec.const _).pair Primrec.id)
theorem sepId_prim : Primrec sepId :=
  PrimSerialize.encodePair_prim.comp ((Primrec.const _).pair Primrec.id)

def encE (e : Flat) := deserializeDFA binaryPairs (asImage e)

theorem graphId_correct (V : DFA Bool) (e : Flat) :
    NatCodec.natRC (graphId V e) ↔ regularColor V (encE e) := by
  let g : GraphImage := ⟨serializeDFA Machines.boolTable V,asImage e⟩
  change NatCodec.natRC (NatCodec.graphNumber g) ↔ _
  simp [NatCodec.natRC,NatCodec.graph_index_correct,g,vertex,edge,regularColor,colorCover,encE,
    serialize_recognizes]

theorem sepId_correct (V : DFA Bool) (E : DFA (PadPair Bool)) (e : Flat) (hne : ∃ w, acc V w)
    (he : ∀ u v, acc (encE e) (zipPad u v) ↔ acc V u ∧ acc V v ∧ acc E (zipPad u v)) :
    NatCodec.natRS (sepId e) ↔ regularColor V E := by
  change NatCodec.natRS (NatCodec.number (NatCodec.prod NatCodec.image NatCodec.image)
    (diagonalImage,asImage e)) ↔ _
  have hr (rs : List (DFA Bool × DFA Bool)) :
      recognizedSep (deserializeDFA binaryPairs diagonalImage) (encE e) rs ↔
      recognizedSep (eqDFA Machines.boolTable) (within V E) rs := by
    simp only [recognizedSep,diagonalImage,serialize_recognizes,ScopeEnd.diagonalInput,he,within_zip]
  unfold NatCodec.natRS
  rw [NatCodec.number_correct]
  constructor
  · rintro ⟨a,b,h,rs,h'⟩
    cases h
    obtain ⟨ds,_,hd⟩ := (full_diag_budget Machines.boolTable V E rs.length hne).mp
      ⟨rs,Nat.le_refl _,(hr rs).mp h'⟩
    exact ⟨ds,hd⟩
  · rintro ⟨ds,hd⟩
    obtain ⟨rs,_,hr'⟩ := (full_diag_budget Machines.boolTable V E ds.length hne).mpr
      ⟨ds,Nat.le_refl _,hd⟩
    exact ⟨_,_,rfl,rs,(hr rs).mpr hr'⟩

def promise (n : Nat) (c : List Bool → Fin 2) :=
  ∃ p, NatCodec.interpretGraph n = some p ∧
    WirePromise.simple (vertex p) (edge p) ∧ properColor (vertex p) (edge p) c

theorem transport (V : DFA Bool) (E : DFA (PadPair Bool)) (e : Flat) (hne : ∃ w, acc V w)
    (he : ∀ u v, acc (encE e) (zipPad u v) ↔ acc V u ∧ acc V v ∧ acc E (zipPad u v))
    (c : List Bool → Fin 2) (hc : properColor V E c) (hs : WirePromise.simple V E) :
    promise (graphId V e) c ∧
    (NatCodec.natRC (graphId V e) ↔ regularColor V E) ∧
    (NatCodec.natRS (sepId e) ↔ regularColor V E) := by
  refine ⟨?_,(graphId_correct ..).trans ?_,sepId_correct V E e hne he⟩
  · let g : GraphImage := ⟨serializeDFA Machines.boolTable V,asImage e⟩
    refine ⟨g,NatCodec.graph_index_correct g,?_⟩
    have hv (x) : acc (vertex g) x ↔ acc V x := serialize_recognizes _ _ _
    change WirePromise.simple (vertex g) (encE e) ∧ properColor (vertex g) (encE e) c
    simp only [WirePromise.simple,properColor,hv,he]
    refine ⟨⟨fun x hx h => hs.1 x hx h.2.2,?_⟩, fun x y hx hy h => hc x y hx hy h.2.2⟩
    intro x y hx hy h
    obtain ⟨hl,hh⟩ := hs.2 x y hx hy h.2.2
    exact ⟨hl,hy,hx,hh⟩
  · constructor
    · rintro ⟨ds,hcov,hind⟩
      exact ⟨ds,hcov,fun d hd x y hx hy dx dy hxy =>
        hind d hd x y hx hy dx dy ((he x y).mpr ⟨hx,hy,hxy⟩)⟩
    · rintro ⟨ds,hcov,hind⟩
      exact ⟨ds,hcov,fun d hd x y hx hy dx dy hxy =>
        hind d hd x y hx hy dx dy ((he x y).mp hxy).2.2⟩

theorem fixedSimple (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    WirePromise.simple (colorVertexFixed q g) (colorEdgeFixed q g m s) := by
  refine ⟨fun x hx h => rc_seedFixed_promised q g m s x x hx hx h rfl,?_⟩
  intro x y hx hy h
  unfold colorEdgeFixed at *
  rw [NoPadding.padded_accept] at h
  refine ⟨h.1,(NoPadding.padded_accept ..).mpr ?_⟩
  obtain ⟨x',_,rfl⟩ := (binary_vertex_image ..).mp hx
  obtain ⟨y',_,rfl⟩ := (binary_vertex_image ..).mp hy
  let _ := (TapePatterns.symbolAlphabet q g).eq
  apply (compiled_same_length_edge ..).mpr
  exact (sourceEdge_symm _ _ _ _).mp ((compiled_same_length_edge ..).mp h)

noncomputable def tapeFlat (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :=
  edgeFlat (TapePatterns.symbolAlphabet q g) (coloredAlphabetFixed q g)
    (TapePatterns.stepDFA q g m) (colorVertexFixed q g)

theorem tapeFlat_prim (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    Primrec (tapeFlat q g m) := edgeFlat_prim .. 

theorem correctness (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    let a := TapePatterns.symbolAlphabet q g
    let e := tapeFlat q g m ((Tape.encode s).map (alphabetIndex a))
    promise (graphId (colorVertexFixed q g) e) (seedTwoColorFixed q g) ∧
    (NatCodec.natRC (graphId (colorVertexFixed q g) e) ↔ haltsAt m s) ∧
    (NatCodec.natRS (sepId e) ↔ haltsAt m s) := by
  let a := TapePatterns.symbolAlphabet q g
  let V := colorVertexFixed q g
  have hne : ∃ w, acc V w :=
    ⟨encode (binaryCode (coloredAlphabetFixed q g)) [],(compiled_on_encoding ..).mpr rfl⟩
  let _ := a.eq
  have h := transport V (colorEdgeFixed q g m s) _ hne
    (edgeFlat_exact a (coloredAlphabetFixed q g) (TapePatterns.stepDFA q g m) V (Tape.encode s))
    _ (rc_seedFixed_promised q g m s) (fixedSimple q g m s)
  exact ⟨h.1,h.2.1.trans (rc_seedFixed ..),h.2.2.trans (rc_seedFixed ..)⟩

#print axioms correctness
end WireC2
