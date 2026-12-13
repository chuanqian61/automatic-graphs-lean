import RawDegree
import TapePatterns

/-! Actual initial and terminal block automata for any fixed starting
configuration. Rows have 2n+4 data cells, with two end delimiters. -/
namespace RawEnds
open RawDegree RevTape Machines RawAssembly
variable {Q G A : Type}

def threshold (s : Tape.Config Q G) := (Tape.width s - 3) / 2
theorem fits_iff (s : Tape.Config Q G) (n : Nat) :
    Tape.width s ≤ 2*n+4 ↔ threshold s ≤ n := by unfold threshold;omega

def headBlock (s : Tape.Config Q G) (t : Bool) : Text Q G :=
  .head (if t then .down else .up) ::
    (List.range (2*threshold s+4)).map fun i =>
      .data ((Tape.encode s)[i]?,none,decide (i<4),t)
def fill (t : Bool) : Symbol Q G := .data (none,none,false,t)
def endpoint (s : Tape.Config Q G) (t : Bool) (n : Nat) :=
  if t then last s n else first s n

theorem row_form (s : Tape.Config Q G) (t : Bool) (n : Nat) (h : Tape.width s ≤ 2*n+4) :
    row (endpoint s t n) =
    headBlock s t ++ List.replicate (2*(n-threshold s)) (fill t) ++ [.stop] := by
  let w := 2*threshold s+4
  let a : Nat → Symbol Q G := fun i => .data ((Tape.encode s)[i]?,none,decide (i<4),t)
  have h0 : threshold s ≤ n := (fits_iff s n).mp h
  have h1 : Tape.width s ≤ w := (fits_iff s (threshold s)).mpr (Nat.le_refl _)
  have hm : (cols (endpoint s t n)).map Symbol.data = (List.range (2*n+4)).map a := by
    have hsize : (endpoint s t n).size-2 = 2*n+4 := by cases t <;> rfl
    rw [cols,hsize,List.map_map]
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    cases t <;> simp [a,endpoint,col,last,first,frame,RevTape.empty,hi']
  have hx : (List.range (2*(n-threshold s))).map (fun i => a (w+i)) =
      List.replicate (2*(n-threshold s)) (fill t) := by
    have hw : 4 ≤ w := by unfold w;omega
    have eq : (fun i => a (w+i)) = (fun _ : Nat => fill (Q:=Q) (G:=G) t) := by
      funext i
      have ht : (Tape.encode s).length ≤ w+i := by rw [Tape.len];omega
      simp [a,fill,List.getElem?_eq_none ht,show ¬w+i<4 by omega]
    rw [eq,List.map_const',List.length_range]
  have hp : (endpoint s t n).payload.1 = (if t then .down else .up) := by cases t <;> rfl
  rw [RawDegree.row,hp,hm,show 2*n+4=w+2*(n-threshold s) by unfold w;omega,
    List.range_add,List.map_append,List.map_map,Function.comp_def,hx]
  simp only [headBlock,List.cons_append,List.append_assoc,w,a]

def pair (t : Bool) (x : Symbol Q G) :=
  if t then (Symbol.blank,x) else (x,Symbol.blank)

def scanner (a : Table (Symbol Q G)) (s : Tape.Config Q G) (t : Bool) :=
  let p := prod a a
  let atom := pair (Q:=Q) (G:=G) t (fill t)
  cat (TapePatterns.wordDFA p ((headBlock s t).map (pair t)))
    (cat (star (TapePatterns.wordDFA p [atom,atom])) (TapePatterns.wordDFA p [pair t .stop]))

theorem rep_add (m n : Nat) (x : A) : List.replicate (m+n) x =
    List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

theorem doubles (a : Table A) (x : A) (w : List A) :
    acc (star (TapePatterns.wordDFA a [x,x])) w ↔ ∃ n, w=List.replicate (2*n) x := by
  rw [star_ok]
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0,rfl⟩
    | snoc _ _ h ih =>
      obtain ⟨n,rfl⟩ := ih
      exact ⟨n+1,by rw [(TapePatterns.exactWord ..).mp h,Nat.mul_succ,rep_add];rfl⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [Nat.mul_succ,rep_add]
      exact .snoc ih (by simp) ((TapePatterns.exactWord ..).mpr rfl)

theorem scanner_ok (a : Table (Symbol Q G)) (s : Tape.Config Q G) (t : Bool)
    (w : List (Symbol Q G × Symbol Q G)) :
    acc (scanner a s t) w ↔ ∃ n, Tape.width s ≤ 2*n+4 ∧
      w = (row (endpoint s t n)).map (pair t) := by
  simp only [scanner,cat_ok,TapePatterns.exactWord,doubles]
  constructor
  · rintro ⟨_,_,rfl,rfl,_,_,rfl,⟨n,rfl⟩,rfl⟩
    have h : Tape.width s ≤ 2*(n+threshold s)+4 := (fits_iff ..).mpr (by omega)
    refine ⟨n+threshold s,h,?_⟩
    simp [row_form s t _ h,List.map_replicate,List.append_assoc]
  · rintro ⟨n,h,rfl⟩
    rw [row_form s t _ h,List.map_append,List.map_append,List.append_assoc,List.map_replicate]
    exact ⟨_,_,rfl,rfl,_,_,rfl,⟨_,rfl⟩,rfl⟩

def initial (a : Table (Symbol Q G)) (s : Tape.Config Q G) := scanner a s false
def ending (a : Table (Symbol Q G)) (s : Tape.Config Q G) := scanner a s true

theorem init_ok (a : Table (Symbol Q G)) (s : Tape.Config Q G) (x y : Text Q G) :
    (∃ w, acc (initial a s) w ∧ w.map Prod.fst=x ∧ w.map Prod.snd=y) ↔
      ∃ u, I s u ∧ x=row u ∧ y=List.replicate u.size .blank := by
  simp only [initial, scanner_ok]
  constructor
  · rintro ⟨_,⟨n,h,rfl⟩,rfl,rfl⟩
    let hi : I s (first s n) := ⟨n,h,rfl⟩
    exact ⟨_,hi,by simp [endpoint,pair,Function.comp_def],
      by simp [endpoint,pair,Function.comp_def,List.map_const',size_row _ (liveI _ _ hi)]⟩
  · rintro ⟨_,⟨n,h,rfl⟩,rfl,rfl⟩
    let hi : I s (first s n) := ⟨n,h,rfl⟩
    exact ⟨_,⟨n,h,rfl⟩,by simp [endpoint,pair,Function.comp_def],
      by simp [endpoint,pair,Function.comp_def,List.map_const',size_row _ (liveI _ _ hi)]⟩

theorem final_ok (a : Table (Symbol Q G)) (s : Tape.Config Q G) (x y : Text Q G) :
    (∃ w, acc (ending a s) w ∧ w.map Prod.fst=x ∧ w.map Prod.snd=y) ↔
      ∃ z, Z s z ∧ x=List.replicate z.size .blank ∧ y=row z := by
  simp only [ending, scanner_ok]
  constructor
  · rintro ⟨_,⟨n,h,rfl⟩,rfl,rfl⟩
    let hz : Z s (last s n) := ⟨n,h,rfl⟩
    exact ⟨_,hz,by simp [endpoint,pair,Function.comp_def,List.map_const',size_row _ (liveZ _ _ hz)],
      by simp [endpoint,pair,Function.comp_def]⟩
  · rintro ⟨_,⟨n,h,rfl⟩,rfl,rfl⟩
    let hz : Z s (last s n) := ⟨n,h,rfl⟩
    exact ⟨_,⟨n,h,rfl⟩,by simp [endpoint,pair,Function.comp_def,List.map_const',size_row _ (liveZ _ _ hz)],
      by simp [endpoint,pair,Function.comp_def]⟩

#print axioms init_ok
#print axioms final_ok
end RawEnds
