import Mathlib.Computability.Partrec
import ImageEval
import Decision

namespace FlatEmpty
set_option maxHeartbeats 200000
open Machines Primrec

abbrev Image := Nat × Nat × List (List Nat) × List Bool

def ofFlat (d : Image) : DFAImage := ⟨d.1,d.2.1,d.2.2.1,d.2.2.2⟩

def start (d : Image) := d.2.1 % (d.1+1)
def next (d : Image) (q x : Nat) :=
  ((d.2.2.1.getD q []).getD x 0) % (d.1+1)
def accept (d : Image) (w : List Nat) :=
  d.2.2.2.getD (w.foldl (next d) (start d)) false

theorem start_prim : Primrec start :=
  nat_mod.comp (fst.comp snd) (succ.comp fst)

theorem next_prim : Primrec (fun (x : Image × Nat × Nat) => next x.1 x.2.1 x.2.2) :=
  nat_mod.comp
    ((list_getD 0).comp ((list_getD []).comp (fst.comp (snd.comp (snd.comp fst))) (fst.comp snd)) (snd.comp snd))
    (succ.comp (fst.comp fst))

set_option maxHeartbeats 1500000 in
theorem accept_prim : Primrec₂ accept := by
  apply Primrec₂.mk
  exact (list_getD false).comp (snd.comp (snd.comp (snd.comp fst)))
    (list_foldl snd (start_prim.comp fst) <|
      next_prim.to₂.comp₂ (fst.comp₂ Primrec₂.left) Primrec₂.right)

def wordsAt (alphabet : List Nat) (len : Nat) : List (List Nat) :=
  len.rec [[]] (fun _ ih => alphabet.flatMap fun x => ih.map (x :: ·))

theorem wordsAt_prim : Primrec₂ wordsAt := by
  have step : Primrec₂ (fun (a : List Nat) (p : Nat × List (List Nat)) =>
      a.flatMap (fun x => p.2.map (x :: ·))) := by
    apply Primrec₂.mk
    exact list_flatMap fst <| Primrec₂.mk <|
      list_map (snd.comp (snd.comp fst))
        (Primrec₂.mk (list_cons.comp (snd.comp fst) snd))
  exact nat_rec (const ([[]] : List (List Nat))) step

def words (alphabet : List Nat) (len : Nat) :=
  (List.range (len+1)).flatMap (wordsAt alphabet)

theorem words_prim : Primrec₂ words := by
  apply Primrec₂.mk
  exact list_flatMap (list_range.comp (succ.comp snd)) (wordsAt_prim.comp₂
    (fst.comp₂ Primrec₂.left) Primrec₂.right)

theorem or_prim : Primrec₂ (fun a b : Bool => a || b) :=
  (Primrec.cond fst (const true) snd).to₂

def nonempty (alphabet : List Nat) (d : Image) : Bool :=
  (words alphabet (d.1+1)).foldl (fun seen w => seen || accept d w) false

theorem nonempty_prim : Primrec₂ nonempty := by
  apply Primrec₂.mk
  exact list_foldl (words_prim.comp fst (succ.comp (fst.comp snd))) (const false)
    (or_prim.comp₂ (fst.comp₂ Primrec₂.right)
      (accept_prim.comp₂ (snd.comp₂ Primrec₂.left) (snd.comp₂ Primrec₂.right)))

theorem nonempty_computable : Computable₂ nonempty := nonempty_prim.to_comp

theorem accept_correct (a : Table A) (d : Image) (w : List A) :
    accept d (w.map (alphabetIndex a)) = true ↔ acc (deserializeDFA a (ofFlat d)) w := by
  have hn : next d = IndependentImage.next (ofFlat d) := by
    funext q x
    simp [next,IndependentImage.next,ofFlat,List.getD_eq_getElem?_getD]
  simpa [accept,IndependentImage.accept,hn,start,IndependentImage.start,ofFlat,List.getD_eq_getElem?_getD]
    using IndependentImage.accept_correct a (ofFlat d) w

theorem wordsAt_eq (l : List A) (n : Nat) (f : A → Nat) :
    wordsAt (l.map f) n = (Checks.vectors l n).map (List.map f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (l.map f).flatMap (fun x => (wordsAt (l.map f) n).map (x :: ·)) =
      (l.flatMap (fun x => (Checks.vectors l n).map (x :: ·))).map (List.map f)
    rw [ih]
    simp [List.flatMap_map,List.map_flatMap,List.map_map,Function.comp_def]

theorem words_eq (a : Table A) (n : Nat) :
    words (a.values.map (alphabetIndex a)) n =
    (Machines.words a n).map (List.map (alphabetIndex a)) := by
  simp only [words,Machines.words,List.map_flatMap]
  exact congrArg (fun fn => (List.range (n+1)).flatMap fn) (funext (fun k => wordsAt_eq a.values k (alphabetIndex a)))

theorem foldOr (p : A → Bool) (l : List A) (b : Bool) :
    l.foldl (fun x i => x || p i) b = true ↔ b = true ∨ ∃ x ∈ l, p x = true := by
  induction l generalizing b with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons,ih,Bool.or_eq_true,List.mem_cons]
    aesop

theorem nonempty_correct (a : Table A) (d : Image) :
    nonempty (a.values.map (alphabetIndex a)) d = true ↔
    ∃ w, acc (deserializeDFA a (ofFlat d)) w := by
  simp only [nonempty,foldOr,words_eq,Bool.false_eq_true,false_or,List.mem_map]
  constructor
  · rintro ⟨_,⟨w,_,rfl⟩,h⟩
    exact ⟨w,(accept_correct a d w).mp h⟩
  · rintro ⟨w,hw⟩
    obtain ⟨u,hu,hlen⟩ := short_word (deserializeDFA a (ofFlat d)) w hw
    have htab : (deserializeDFA a (ofFlat d)).tab.values.length = d.1+1 := by
      simp [deserializeDFA,IndexedDFA.runDFA,finTable,ofFlat]
    rw [htab] at hlen
    exact ⟨u.map (alphabetIndex a),⟨u,words_complete a _ u (Nat.le_of_lt hlen),rfl⟩,
      (accept_correct a d u).mpr hu⟩

#print axioms nonempty_computable
#print axioms nonempty_correct

end FlatEmpty
