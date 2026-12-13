import PrimWire
import WireDFA

namespace PrimTabulate
open Machines PrimWire

variable {P S A : Type}

def tabulate [DecidableEq S] (states : P → List S) (alphabet : List A)
    (start : P → S) (step : P → S → A → S) (out : P → S → Bool) (p : P) : Flat :=
  let ss := states p
  (ss.length-1, ss.idxOf (start p),
    ss.map (fun s => alphabet.map (fun a => ss.idxOf (step p s a))),
    ss.map (out p))

theorem tabulate_prim [Primcodable P] [Primcodable S] [Primcodable A] [DecidableEq S]
    {states : P → List S} {alphabet : List A} {start : P → S} {step : P → S → A → S} {out : P → S → Bool}
    (hs : Primrec states) (hi : Primrec start) (ht : Primrec (fun x : (P × S) × A => step x.1.1 x.1.2 x.2))
    (ho : Primrec₂ out) : Primrec (tabulate states alphabet start step out) := by
  have hidx := (Primrec.list_idxOf (α := S))
  have hrow : Primrec (fun p : P × S => alphabet.map (fun a => (states p.1).idxOf (step p.1 p.2 a))) :=
    Primrec.list_map (Primrec.const alphabet)
      ((hidx.comp ht (hs.comp (Primrec.fst.comp Primrec.fst))).to₂)
  exact (Primrec.nat_sub.comp (Primrec.list_length.comp hs) (Primrec.const 1)).pair
    ((hidx.comp hi hs).pair ((Primrec.list_map hs hrow.to₂).pair (Primrec.list_map hs ho)))

theorem recover [DecidableEq S] (ss : List S) (q : S) (h : q ∈ ss) :
    ss[ss.idxOf q]? = some q := by
  have hd : ss.idxOf q < ss.length := List.idxOf_lt_length h
  rw [List.getElem?_eq_getElem hd]
  congr
  exact eq_of_beq (List.findIdx_getElem (p := (· == q)) (xs := ss) (w := hd))

theorem recognition [DecidableEq S] (states : P → List S) (alphabet : Table A)
    (start : P → S) (step : P → S → A → S) (out : P → S → Bool) (p : P)
    (hstart : start p ∈ states p)
    (hstep : ∀ s ∈ states p, ∀ a, step p s a ∈ states p)
    (w : List A) :
    acc (deserializeDFA alphabet (asImage (tabulate states alphabet.values start step out p))) w ↔
      out p (w.foldl (step p) (start p)) = true := by
  let ss := states p
  let d := asImage (tabulate states alphabet.values start step out p)
  have hp : ss.length-1+1 = ss.length := by
    have h := List.length_pos_of_mem hstart
    change 0 < ss.length at h
    omega
  have hi (q : S) (hq : q ∈ ss) : ss.idxOf q % (d.statesMinusOne+1) = ss.idxOf q := by
    change ss.idxOf q % (ss.length-1+1) = ss.idxOf q
    rw [hp,Nat.mod_eq_of_lt (List.idxOf_lt_length hq)]
  have hnext (q : S) (hq : q ∈ ss) (a : A) :
      IndependentImage.next d (ss.idxOf q) (alphabetIndex alphabet a) = ss.idxOf (step p q a) := by
    change (( ((ss.map (fun s => alphabet.values.map
          (fun a => ss.idxOf (step p s a))))[ss.idxOf q]?).getD [])[alphabetIndex alphabet a]?.getD 0) %
      (d.statesMinusOne+1) = ss.idxOf (step p q a)
    rw [List.getElem?_map,recover ss q hq]
    simp only [Option.map,Option.getD,List.getElem?_map]
    unfold alphabetIndex
    letI := alphabet.eq
    rw [recover _ a (alphabet.all a)]
    exact hi _ (hstep q hq a)
  have hfold (w : List A) (q : S) (hq : q ∈ ss) :
      (w.map (alphabetIndex alphabet)).foldl (IndependentImage.next d) (ss.idxOf q) =
        ss.idxOf (w.foldl (step p) q) ∧ w.foldl (step p) q ∈ ss := by
    induction w generalizing q with
    | nil => exact ⟨rfl,hq⟩
    | cons a w ih =>
      simp only [List.map_cons,List.foldl_cons,hnext q hq a]
      exact ih _ (hstep q hq a)
  rw [← IndependentImage.accept_correct]
  change IndependentImage.accept d (w.map (alphabetIndex alphabet)) = true ↔ _
  unfold IndependentImage.accept IndependentImage.start
  change (ss.map (out p))[((w.map (alphabetIndex alphabet)).foldl (IndependentImage.next d)
    (ss.idxOf (start p) % (d.statesMinusOne+1)))]?.getD false = true ↔ _
  rw [hi _ hstart,(hfold w _ hstart).1,List.getElem?_map,recover _ _ (hfold w _ hstart).2]
  rfl

end PrimTabulate
