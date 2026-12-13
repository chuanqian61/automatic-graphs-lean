import PrimWire
import SerializedReductions

namespace PrimConvolution
open Machines

def bitIndex (x : Bool) := if x then 0 else 1
def optIndex (x : Option Bool) := x.elim 0 (fun b => bitIndex b + 1)
def charIndex (x : Option Bool × Option Bool) := 3*optIndex x.1 + optIndex x.2

theorem bitIndex_correct (b : Bool) : bitIndex b = alphabetIndex boolTable b := by
  cases b <;> rfl

theorem charIndex_correct (p : Option Bool × Option Bool) :
    charIndex p = alphabetIndex SerializedReductions.binaryPairs p := by
  obtain ⟨a,b⟩ := p
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some b => cases b <;> rfl
  | some a =>
    cases a <;> cases b with
    | none => rfl
    | some b => cases b <;> rfl

def padIndices (p : List Bool × List Bool) : List Nat :=
  (List.range (max p.1.length p.2.length)).map (fun i =>
    charIndex (p.1[i]?,p.2[i]?))

theorem pad_correct (u v : List Bool) :
    padIndices (u,v) = (zipPad u v).map (alphabetIndex SerializedReductions.binaryPairs) := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp [padIndices,zipPad]
    | cons b bs ih =>
      rw [zipPad]
      simp only [padIndices, Prod.fst, Prod.snd,List.length_nil,List.length_cons,Nat.zero_max,
        List.range_succ_eq_map,List.map_cons,List.map_map,List.getElem?_cons_succ,List.getElem?_nil,
        List.getElem?_cons_zero, Function.comp_apply, charIndex_correct] at *
      congr 1
  | cons a as ih =>
    cases v with
    | nil =>
      rw [zipPad]
      simpa only [padIndices,Prod.fst,Prod.snd,List.length_nil,List.length_cons,Nat.max_zero,
        List.range_succ_eq_map,List.map_cons,List.map_map,List.getElem?_cons_succ,List.getElem?_nil,
        List.getElem?_cons_zero, Function.comp_apply,charIndex_correct] using congrArg
          (fun l => alphabetIndex SerializedReductions.binaryPairs (some a,none) :: l) (ih [])
    | cons b bs =>
      rw [zipPad]
      simpa only [padIndices,Prod.fst,Prod.snd,List.length_cons,Nat.succ_max_succ,
        List.range_succ_eq_map,List.map_cons,List.map_map,List.getElem?_cons_succ,
        List.getElem?_cons_zero, Function.comp_apply,charIndex_correct] using congrArg
          (fun l => alphabetIndex SerializedReductions.binaryPairs (some a,some b) :: l) (ih bs)

theorem optIndex_prim : Primrec optIndex :=
  (Primrec.option_casesOn Primrec.id (Primrec.const 0)
    ((Primrec.succ.comp ((Primrec.dom_bool bitIndex).comp Primrec.snd))).to₂).of_eq
      (fun x => by cases x <;> rfl)

theorem charIndex_prim : Primrec charIndex :=
  Primrec.nat_add.comp
    (Primrec.nat_mul.comp (Primrec.const 3) (optIndex_prim.comp Primrec.fst))
    (optIndex_prim.comp Primrec.snd)

theorem padIndices_prim : Primrec padIndices := by
  unfold padIndices
  apply Primrec.list_map (Primrec.list_range.comp
    (Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)))
  exact (charIndex_prim.comp
    ((Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).pair
     (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))).to₂

def vertex (d : PrimWire.Flat) (w : List Bool) := PrimWire.accept (d,w.map bitIndex)
def edge (d : PrimWire.Flat) (v w : List Bool) := PrimWire.accept (d,padIndices (v,w))

theorem vertex_prim : Primrec₂ vertex := by
  exact (PrimWire.accept_prim.comp (Primrec.fst.pair
    (Primrec.list_map Primrec.snd ((Primrec.dom_bool bitIndex).comp Primrec.snd).to₂))).to₂

theorem edge_prim : Primrec (fun p : PrimWire.Flat × List Bool × List Bool => edge p.1 p.2.1 p.2.2) :=
  PrimWire.accept_prim.comp (Primrec.fst.pair (padIndices_prim.comp Primrec.snd))

theorem vertex_correct (d : PrimWire.Flat) (w : List Bool) :
    vertex d w = true ↔ acc (deserializeDFA boolTable (PrimWire.asImage d)) w := by
  change PrimWire.accept (d,w.map bitIndex) = true ↔ _
  have h : bitIndex = alphabetIndex boolTable := funext bitIndex_correct
  rw [h]
  exact PrimWire.accept_correct boolTable (PrimWire.asImage d) w

theorem edge_correct (d : PrimWire.Flat) (v w : List Bool) :
    edge d v w = true ↔ acc (deserializeDFA SerializedReductions.binaryPairs (PrimWire.asImage d)) (zipPad v w) := by
  unfold edge
  rw [pad_correct]
  exact PrimWire.accept_correct SerializedReductions.binaryPairs (PrimWire.asImage d) (zipPad v w)

end PrimConvolution
