import JRealized
namespace JRealized
open Machines PrimDFA PrimWire PrimBC73 RawScanners RawAssembly FixedBlocks
open A07Standard FixedSource RawDegree
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)

def stem (tick : Bool) : List (Sym Q) :=
  [.head (if tick then .down else .up),firstData S tick,fourth S tick,fourth S tick,fourth S tick]
def extra (b : Nat) := 2*((b+1)/2)-b

theorem header_shape (tick : Bool) (b : Nat) :
    RawEnds.headBlock (seed S b) tick = (stem S tick ++ List.replicate b (alpha S tick)) ++
      List.replicate (extra b) (beta tick) := by
  have hu := index_data S tick b (extra b)
  have he : 2*RawEnds.threshold (seed S b)+4=4+b+extra b := by
    rw [RawEnds.threshold,width];unfold extra;omega
  rw [RawEnds.headBlock,he,word_shape]
  exact congrArg (_ :: ·) hu

theorem replicate_prim (x : Nat) : Primrec (fun n => List.replicate n x) := by
  have h : (fun n => List.replicate n x) = (fun n => (List.range n).map (fun _ => x)) := by
    funext n; simp [List.map_const']
  rw [h]
  exact Primrec.list_map Primrec.list_range (Primrec.const _).to₂

theorem extra_prim : Primrec extra :=
  Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 2)
    (Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))
      (Primrec.const 2))) Primrec.id

theorem stem_prim (tick : Bool) (f : Sym Q → Nat) :
    Primrec (fun b => (RawEnds.headBlock (seed S b) tick).map f) := by
  simp only [header_shape,List.map_append,List.map_replicate]
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.const _) (replicate_prim _))
    ((replicate_prim _).comp extra_prim)

theorem literal (a : Table (Sym Q)) (tick : Bool) :
    Realized (prod a a) (fun b => TapePatterns.wordDFA (prod a a)
      ((RawEnds.headBlock (seed S b) tick).map (RawEnds.pair tick))) := by
  apply wordR
  simp only [List.map_map]
  exact stem_prim S tick _

#print axioms literal
end JRealized
