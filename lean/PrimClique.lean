import PrimConvolution
import PrimListOps
import PrimRowWidth
import PrimParse
import ClassificationAssembly

set_option maxHeartbeats 5000000

namespace PrimClique
open Machines
abbrev Word := List Bool
abbrev Flat := PrimWire.Flat

def wordBits (xs : List Nat) : Word := xs.map (· == 0)

theorem wordBits_prim : Primrec wordBits :=
  Primrec.list_map Primrec.id ((Primrec.eq.comp Primrec.snd (Primrec.const 0))).to₂

def allWords (n : Nat) : List Word :=
  (List.range (n+1)).flatMap fun k => (PrimRowWidth.payload (2,k)).map wordBits

theorem allWords_prim : Primrec allWords :=
  Primrec.list_flatMap (Primrec.list_range.comp Primrec.succ)
    (Primrec.list_map (PrimRowWidth.payload_prim.comp ((Primrec.const 2).pair Primrec.snd))
      (wordBits_prim.comp Primrec.snd).to₂).to₂

theorem word_range (n : Nat) (w : Word) : w ∈ allWords n ↔ w.length ≤ n := by
  unfold allWords
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨k,hk,hw⟩
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    have h := (PrimRowWidth.payload_exact ..).mp hv
    simp only [wordBits,List.length_map,h.1]
    have := List.mem_range.mp hk
    omega
  · intro hw
    refine ⟨w.length,List.mem_range.mpr (by omega),List.mem_map.mpr ?_⟩
    refine ⟨w.map PrimConvolution.bitIndex,(PrimRowWidth.payload_exact ..).mpr ⟨by simp,?_⟩,?_⟩
    · intro v hv
      obtain ⟨b,_,rfl⟩ := List.mem_map.mp hv
      cases b <;> decide
    · simp only [wordBits,List.map_map]
      rw [show ((fun x : Nat => x == 0) ∘ PrimConvolution.bitIndex) = id by
        funext x; cases x <;> rfl]
      simp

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

def extendVec (p : List Word × List (List Word)) :=
  p.1.flatMap fun w => p.2.map (w :: ·)

def tuples (p : Nat × Nat) : List (List Word) :=
  Nat.rec [[]] (fun _ l => extendVec (allWords p.1,l)) p.2

theorem extendVec_prim : Primrec extendVec := by
  unfold extendVec
  apply Primrec.list_flatMap Primrec.fst
  have h : Primrec (fun p : (List Word × List (List Word)) × Word => p.1.2.map (p.2 :: ·)) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact h.to₂

theorem tuples_prim : Primrec tuples := by
  unfold tuples
  exact Primrec.nat_rec' Primrec.snd (Primrec.const [[]])
    (extendVec_prim.comp ((allWords_prim.comp (Primrec.fst.comp Primrec.fst)).pair
      (Primrec.snd.comp Primrec.snd))).to₂

theorem tuples_correct (n k : Nat) (xs : List Word) :
    xs ∈ tuples (n,k) ↔ xs.length = k ∧ ∀ w ∈ xs, w.length ≤ n := by
  induction k generalizing xs with
  | zero => cases xs <;> simp [tuples]
  | succ k ih =>
    cases xs with
    | nil => simp [tuples,extendVec,List.mem_flatMap]
    | cons x xs =>
      change x::xs ∈ extendVec (allWords n, tuples (n,k)) ↔ _
      simp [extendVec, List.mem_flatMap,List.mem_map,ih,word_range,and_left_comm,and_comm,forall_eq_or_imp]

def checkPair (p : Flat × Word × Word) : Bool :=
  if p.2.1 = p.2.2 then false else PrimConvolution.edge p.1 p.2.1 p.2.2

theorem checkPair_prim : Primrec checkPair :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.const false) PrimConvolution.edge_prim

def allPairs (p : Flat × List Word) : Bool :=
  p.2.rec true (fun x xs y => bif y then xs.all (fun z => checkPair (p.1,x,z)) else false)

theorem allPairs_prim : Primrec allPairs := by
  have row : Primrec (fun p : (Flat × List Word) × Word × List Word × Bool =>
      p.2.2.1.all (fun z => checkPair (p.1.1,p.2.1,z))) := by
    apply PrimListOps.all (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    exact (checkPair_prim.comp ((Primrec.fst.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd))).to₂
  exact Primrec.list_rec Primrec.snd (Primrec.const true)
    (Primrec.cond (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) row (Primrec.const false)).to₂

def vv (v : Flat) := deserializeDFA boolTable (PrimWire.asImage v)
def ee (e : Flat) := deserializeDFA SerializedReductions.binaryPairs (PrimWire.asImage e)

theorem checkPair_correct (e : Flat) (x y : Word) :
    checkPair (e,x,y) = true ↔ x ≠ y ∧ acc (ee e) (zipPad x y) := by
  by_cases h : x = y <;> simp [checkPair,h,PrimConvolution.edge_correct,ee]

theorem allPairs_correct (e : Flat) (l : List Word) :
    allPairs (e,l) = true ↔ l.Pairwise (fun x y => x ≠ y ∧ acc (ee e) (zipPad x y)) := by
  induction l with
  | nil => simp [allPairs]
  | cons x xs ih =>
    change (bif allPairs (e,xs) then xs.all (fun z => checkPair (e,x,z)) else false) = true ↔ _
    rw [List.pairwise_cons,←ih]
    cases allPairs (e,xs) <;> simp [List.all_eq_true,checkPair_correct]

def check (p : Flat × Flat × List Word) : Bool :=
  bif p.2.2.all (PrimConvolution.vertex p.1) then allPairs p.2 else false

theorem check_prim : Primrec check := by
  have hx : Primrec (fun p : Flat × Flat × List Word =>
      p.2.2.all (PrimConvolution.vertex p.1)) :=
    PrimListOps.all (Primrec.snd.comp Primrec.snd)
      (PrimConvolution.vertex_prim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂
  exact Primrec.cond hx (allPairs_prim.comp Primrec.snd) (Primrec.const false)

theorem check_correct (v e : Flat) (l : List Word) :
    check (v,e,l) = true ↔ tupleClique (vv v) (ee e) l.get := by
  have h : check (v,e,l) = true ↔
      l.all (PrimConvolution.vertex v) = true ∧ allPairs (e,l) = true := by
    unfold check
    cases l.all (PrimConvolution.vertex v) <;> simp
  rw [h, List.all_eq_true, allPairs_correct,List.pairwise_iff_get,tupleClique]
  apply and_congr_left
  intro _
  constructor
  · intro h i
    exact (PrimConvolution.vertex_correct v _).mp (h _ (List.get_mem l i))
  · intro h w hw
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hw
    exact (PrimConvolution.vertex_correct v _).mpr (h i)
end PrimClique
