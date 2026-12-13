import PortsReturn
import RawDegree

namespace FixedSource
open A07Standard RawDegree RevTape
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)
abbrev Sym (Q : Type) := Symbol (FoldedTape.State Q) (FoldedTape.Cell TapeAlphabet)
abbrev Col (Q : Type) := Column (FoldedTape.State Q) (FoldedTape.Cell TapeAlphabet)

def firstData (tick : Bool) : Sym Q := .data (some (hd S),none,true,tick)
def fourth (tick : Bool) : Sym Q := .data (some (one S),none,true,tick)
def alpha (tick : Bool) : Sym Q := .data (some (one S),none,false,tick)
def beta (tick : Bool) : Sym Q := .data (none,none,false,tick)

def header (p : Phase) (tick : Bool) (b z : ℕ) : List (Sym Q) :=
  [.head p,firstData S tick,fourth S tick,fourth S tick,fourth S tick] ++
    List.replicate b (alpha S tick) ++ List.replicate z (beta tick) ++ [.stop]

def indexed (tick : Bool) (b i : ℕ) : Sym Q :=
  .data ((hd S :: List.replicate (b+3) (one S))[i]?,none,decide (i<4),tick)

theorem index_ones (tick : Bool) (b : ℕ) :
    (List.range b).map (fun i => indexed S tick b (4+i)) =
      List.replicate b (alpha S tick) := by
  have h : (List.range b).map (fun i => indexed S tick b (4+i)) =
      (List.range b).map (fun _ => alpha S tick) := by
    apply List.map_congr_left
    intro i hi
    have := List.mem_range.mp hi
    simp [indexed,alpha,show 4+i=i+3+1 by omega,List.getElem?_replicate,
      show i+3 < b+3 by omega,show ¬i+3+1<4 by omega]
  rw [h,List.map_const',List.length_range]

theorem index_zeros (tick : Bool) (b z : ℕ) :
    (List.range z).map (fun i => indexed S tick b (4+b+i)) =
      List.replicate z (beta tick) := by
  have h : (List.range z).map (fun i => indexed S tick b (4+b+i)) =
      (List.range z).map (fun _ => beta tick) := by
    apply List.map_congr_left
    intro i _
    simp [indexed,beta,show 4+b+i=b+i+3+1 by omega,List.getElem?_replicate,
      show ¬b+i+3 < b+3 by omega,show ¬b+i+3+1<4 by omega]
  rw [h,List.map_const',List.length_range]

theorem index_data (tick : Bool) (b z : ℕ) :
    (List.range (4+b+z)).map (indexed S tick b) =
      [firstData S tick,fourth S tick,fourth S tick,fourth S tick] ++
      List.replicate b (alpha S tick) ++ List.replicate z (beta tick) := by
  rw [List.range_add,List.map_append,List.map_map,Function.comp_def,index_zeros,
    List.range_add,List.map_append,List.map_map,Function.comp_def,index_ones]
  have h : (List.range 4).map (indexed S tick b) =
      [firstData S tick,fourth S tick,fourth S tick,fourth S tick] := by
    change [indexed S tick b 0,indexed S tick b 1,indexed S tick b 2,indexed S tick b 3] = _
    simp [indexed,firstData,fourth,List.getElem?_replicate]
  rw [h]

theorem row_shape (b n : ℕ) (hn : b ≤ 2*n) (p : Phase) (t : Bool) :
    row (frame n p (RevTape.empty (seed S b)) (if t then 2*n+4 else 0)) =
      header S p t b (2*n-b) := by
  let f := frame n p (RevTape.empty (seed S b)) (if t then 2*n+4 else 0)
  have h : (cols f).map Symbol.data = (List.range (4+b+(2*n-b))).map (indexed S t b) := by
    rw [cols,List.map_map,show f.size-2=4+b+(2*n-b) by change 2*n+6-2=_;omega]
    apply List.map_congr_left
    intro i hi
    have he : i<2*n+4 := by have := List.mem_range.mp hi;omega
    cases t <;> simp [Function.comp_def,col,f,frame,RevTape.empty,indexed,word_shape,he]
  change row f = _
  rw [row,h,index_data]
  rfl

theorem initial_shape (b n : ℕ) (hn : b < 2*n) :
    row (first (seed S b) n) = header S .up false b (2*n-b) :=
  row_shape S b n hn.le .up false

theorem terminal_shape (b n : ℕ) (hn : b < 2*n) :
    row (last (seed S b) n) = header S .down true b (2*n-b) :=
  row_shape S b n hn.le .down true

#print axioms initial_shape
#print axioms terminal_shape
end FixedSource
