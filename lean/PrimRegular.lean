import FlatRS
import ClassificationAssembly

namespace FlatRS
open Machines Primrec
set_option maxHeartbeats 500000
set_option pp.proofs false

def store (d : DFA Bool) : I := PrimWire.fromImage (serializeDFA boolTable d)
def pack (l : List (DFA Bool × DFA Bool)) : List Rect :=
  l.map fun pair => (store pair.1,store pair.2)

theorem store_correct (d : DFA Bool) (u : List Bool) : acc (unary (store d)) u ↔ acc d u :=
  serialize_recognizes boolTable d u

theorem pack_cover (l : List (DFA Bool × DFA Bool)) (u v : List Bool) :
    (∃ r ∈ payload (pack l), acc r.1 u ∧ acc r.2 v) ↔ ∃ r ∈ l, acc r.1 u ∧ acc r.2 v := by
  simp only [payload,pack,List.map_map,List.mem_map,Function.comp_apply]
  constructor
  · rintro ⟨r,⟨s,hs,rfl⟩,h₁,h₂⟩
    exact ⟨s,hs,(store_correct ..).mp h₁,(store_correct ..).mp h₂⟩
  · rintro ⟨r,hr,h₁,h₂⟩
    exact ⟨_,⟨r,hr,rfl⟩,(store_correct ..).mpr h₁,(store_correct ..).mpr h₂⟩

theorem pack_sound (p q : DFA (PadPair Bool)) (l : List (DFA Bool × DFA Bool))
    (h : recognizedSep p q l) : recognizedSep p q (payload (pack l)) :=
  ⟨fun u v hu => (pack_cover ..).mpr (h.1 u v hu),
   fun u v hv hw => h.2 u v hv ((pack_cover ..).mp hw)⟩

def separated (b : Bool) (p : Pair) :=
  ∃ l, recognizedSep (pD b p) (qD b p) l

theorem separated_regular (p : Pair) :
    separated true p ↔ regularColor (unary p.1) (relation p.2) := by
  have hh := diag_budget boolTable (unary p.1) (relation p.2)
  constructor
  · rintro ⟨rs,hr⟩
    obtain ⟨ds,_,hd⟩ := (hh rs.length).mp ⟨rs,le_rfl,hr⟩
    exact ⟨ds,hd⟩
  · rintro ⟨ds,hd⟩
    obtain ⟨rs,_,hr⟩ := (hh ds.length).mpr ⟨ds,le_rfl,hd⟩
    exact ⟨rs,hr⟩

def certCodec := NatCodec.list (NatCodec.prod PrimParse.flatCodec PrimParse.flatCodec)
def readCert := NatCodec.interpret certCodec

theorem readCert_prim : Primrec readCert :=
  PrimParse.interpret_prim _ (PrimParse.listGet _
    (PrimParse.prodGet _ _ PrimParse.flatGet PrimParse.flatGet))

def trial (b : Bool) (x : Pair × Nat) : Bool :=
  ((readCert x.2).map (fun l => valid b (x.1.1,x.1.2,l))).getD false

theorem trial_prim (b : Bool) : Primrec (trial b) := by
  unfold trial
  apply Primrec.option_getD.comp _ (Primrec.const false)
  apply Primrec.option_map (readCert_prim.comp Primrec.snd)
  exact ((valid_prim b).comp ((fst.comp (fst.comp fst)).pair
    ((snd.comp (fst.comp fst)).pair snd))).to₂

theorem trial_spec (b : Bool) (p : Pair) :
    separated b p ↔ ∃ n, trial b (p,n) = true := by
  constructor
  · rintro ⟨l,hl⟩
    refine ⟨NatCodec.number certCodec (pack l),?_⟩
    simp only [trial,readCert,NatCodec.number_correct,Option.map_some,Option.getD_some]
    exact (valid_correct ..).mpr (pack_sound _ _ _ hl)
  · rintro ⟨n,hn⟩
    simp only [trial] at hn
    cases he : readCert n with
    | none => simp [he] at hn
    | some l =>
      simp only [he,Option.map_some,Option.getD_some] at hn
      exact ⟨payload l,(valid_correct ..).mp hn⟩

def test (b : Bool) (x : Nat × Nat) : Bool :=
  ((PrimParse.flatPair x.1).map (fun p => trial b (p,x.2))).getD false

theorem test_prim (b : Bool) : Primrec (test b) := by
  unfold test
  apply Primrec.option_getD.comp _ (Primrec.const false)
  exact Primrec.option_map (PrimParse.flatPair_prim.comp fst)
    (((trial_prim b).comp (snd.pair (snd.comp fst))).to₂)

theorem graph_parse (n : Nat) :
    NatCodec.interpretGraph n =
      (PrimParse.flatPair n).map (fun (v,e) =>
        (⟨PrimWire.asImage v,PrimWire.asImage e⟩ : SerializedReductions.GraphImage)) := by
  have he : NatCodec.interpretGraph n =
      (NatCodec.interpret (NatCodec.prod NatCodec.image NatCodec.image) n).map
        (fun (v,e) => (⟨v,e⟩ : SerializedReductions.GraphImage)) := by
    unfold NatCodec.interpretGraph NatCodec.interpret NatCodec.graph NatCodec.reprEquiv
    cases h : NatCodec.unpack n with
    | none => rfl
    | some bs =>
      simp only [Option.some_bind]
      cases h' : NatCodec.Codec.get (NatCodec.prod NatCodec.image NatCodec.image) bs with
      | none => simp [h']
      | some t =>
        obtain ⟨⟨v,e⟩,rest⟩ := t
        cases rest <;> simp [h']
  rw [he, ← PrimParse.flatPair_correct]
  cases PrimParse.flatPair n <;> rfl

theorem natRS_spec (c : Nat) : NatCodec.natRS c ↔ ∃ n, test false (c,n) = true := by
  unfold NatCodec.natRS
  rw [← PrimParse.flatPair_correct]
  simp only [test]
  cases h : PrimParse.flatPair c with
  | none => simp
  | some p =>
    obtain ⟨i,j⟩ := p
    refine Iff.trans ?_ (trial_spec false (i,j))
    constructor
    · rintro ⟨p,q,he,hs⟩
      have hpair : (PrimParse.toImage i,PrimParse.toImage j) = (p,q) :=
        Option.some.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
      exact hs
    · intro hs
      exact ⟨PrimParse.toImage i,PrimParse.toImage j,rfl,hs⟩

theorem natRC_spec (c : Nat) : NatCodec.natRC c ↔ ∃ n, test true (c,n) = true := by
  unfold NatCodec.natRC
  rw [graph_parse]
  simp only [test]
  cases h : PrimParse.flatPair c with
  | none => simp
  | some p =>
    obtain ⟨i,j⟩ := p
    refine Iff.trans ?_ ((separated_regular (i,j)).symm.trans (trial_spec true (i,j)))
    constructor
    · rintro ⟨p,he,hr⟩
      have hg : (⟨PrimWire.asImage i,PrimWire.asImage j⟩ : SerializedReductions.GraphImage) = p :=
        Option.some.inj he
      subst p
      exact hr
    · intro hr
      exact ⟨⟨PrimWire.asImage i,PrimWire.asImage j⟩,rfl,hr⟩

def rsCertificate : A07Standard.Certificate NatCodec.natRS :=
  ⟨fun x n => test false (x,n),(test_prim false).to_comp.to₂,natRS_spec⟩
def rcCertificate : A07Standard.Certificate NatCodec.natRC :=
  ⟨fun x n => test true (x,n),(test_prim true).to_comp.to₂,natRC_spec⟩

theorem natRS_re : REPred NatCodec.natRS := rsCertificate.recursivelyEnumerable
theorem natRC_re : REPred NatCodec.natRC := rcCertificate.recursivelyEnumerable
#print axioms natRS_re
#print axioms natRC_re

end FlatRS
