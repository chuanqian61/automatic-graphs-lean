import JLiteral
import WideNegative
import WideScanner
import WideGeometry
import StrongC2

/- The numeric forest reduction here is the fixed mixed-key variant with
   all-width headers and arbitrary terminal keys. It does not identify this
   family with the separate same-key even grammar of JMergerReduction. -/
namespace WideBinary
open Machines FixedBlocks FixedSource A07Standard PrimWire PrimDFA RawAssembly
open ForestWalk (Path NoTurn TreeLike)
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet) (a : Table (Sym Q))

def stem (b : ℕ) : List (Pair Q) :=
  ((JRealized.stem S false ++ List.replicate b (alpha S false)) ++ [beta false]).map pairAt

theorem stem_code (f : Pair Q → ℕ) : Primrec (fun b => (stem S b).map f) := by
  simp only [stem,List.map_map,List.map_append,List.map_replicate]
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.const _) (JRealized.replicate_prim _)) (Primrec.const _)

theorem packet_eq (b z : ℕ) :
    packet S b z = stem S b ++ List.replicate z (pairAt (beta false)) ++ [pairAt .stop] := by
  simp [packet,header,stem,JRealized.stem,List.map_replicate,List.replicate_succ]

def prefixD (b : ℕ) := cat (repeated (Machines.prod a a) (.blank,.blank))
  (TapePatterns.wordDFA (Machines.prod a a) (stem S b))

def tailD (d : DFA (Pair Q)) := cat (repeated (Machines.prod a a) (pairAt (beta false)))
  (cat (TapePatterns.wordDFA (Machines.prod a a) [pairAt .stop]) d)

def dag (d : DFA (Pair Q)) (b : ℕ) := cat (prefixD S a b) (tailD a d)

theorem dag_on (d : DFA (Pair Q)) (b : ℕ) (w : List (Pair Q)) :
    acc (dag S a d b) w ↔ ∃ k z v,
      w=List.replicate k (.blank,.blank) ++ packet S b z ++ v ∧ acc d v := by
  simp only [dag,prefixD,tailD,cat_ok,repeated_ok,TapePatterns.exactWord,packet_eq]
  constructor
  · rintro ⟨_,_,rfl,⟨_,_,rfl,⟨k,rfl⟩,rfl⟩,⟨_,_,rfl,⟨z,rfl⟩,⟨_,v,rfl,rfl,hv⟩⟩⟩
    exact ⟨k,z,v,by simp,hv⟩
  · rintro ⟨k,z,v,rfl,hv⟩
    refine ⟨_,_,?_,⟨_,_,rfl,⟨k,rfl⟩,rfl⟩,⟨_,_,rfl,⟨z,rfl⟩,⟨_,v,rfl,rfl,hv⟩⟩⟩
    simp

variable (q : Table (FoldedTape.State Q)) (g : Table (FoldedTape.Cell TapeAlphabet))

def V := binaryD a (universal _)
def rel (b : ℕ) := JRealized.sym (dag S a (suffix S a q g) b)
def E (b : ℕ) := binaryE a (rel S a q g b)

theorem raw_eq (b : ℕ) : sameLengthEdge (rel S a q g b) =
    (fun x y => WideRaw S b x y ∨ WideRaw S b y x) := by
  funext x y
  apply propext
  have h (u v) : sameLengthEdge (dag S a (suffix S a q g) b) u v ↔ WideRaw S b u v := by
    rw [←exact_raw S a q g b,original,sameLengthEdge,dag_on]
  simp only [rel,JRealized.sym,sameLengthEdge,either_ok,RawScanners.preMap_ok,map_zip_swap,←h]
  constructor
  · rintro ⟨he,hx|hy⟩
    · exact .inl ⟨he,hx⟩
    · exact .inr ⟨he.symm,hy⟩
  · rintro (⟨he,hx⟩|⟨he,hy⟩)
    · exact ⟨he,.inl hx⟩
    · exact ⟨he.symm,.inr hy⟩

theorem positive (b : ℕ) (h : ∃ n,Frames.run (Tape.next (tape S)) (seed S b) n=none) :
    RegularFamily (V a) (E S a q g b) 2 := by
  obtain ⟨d,hd⟩ := wide_positive S a q g b _ (endTest_weak S a) h
  have hh : coverPred (universal _) (sameLengthEdge (rel S a q g b)) [d,RawPositive.negate d] := by
    rw [raw_eq]
    exact (PortsRC.symm_cover _ _ _).mpr hd
  exact (binary_regular_family a (universal _) _ _).mpr (JReduction.toFamily hh)

theorem binary_iff (b : ℕ) :
    regularColor (V a) (NoPadding.rejectPads (E S a q g b)) ↔
      ∃ n, Frames.run (Tape.next (tape S)) (seed S b) n=none := by
  constructor
  · rintro ⟨ds,h⟩
    have h' : coverPred (V a) (sameLengthEdge (E S a q g b)) ds := by
      simpa only [coverPred,sameLengthEdge,NoPadding.padded_accept,colorCover] using h
    obtain ⟨cs,hcs⟩ := JReduction.fromFamily ((binary_regular_family a (universal _) _ _).mp
      (JReduction.toFamily h'))
    rw [raw_eq] at hcs
    exact (wide_iff S a q g b).mp ⟨cs,(PortsRC.symm_cover _ _ _).mp hcs⟩
  · intro h
    obtain ⟨cs,hcs⟩ := JReduction.fromFamily (positive S a q g b h)
    exact ⟨cs,by simpa only [coverPred,sameLengthEdge,NoPadding.padded_accept,colorCover] using hcs⟩

def D (b : ℕ) (x y : List Bool) :=
  ∃ u v, WideRaw S b u v ∧ x=encode (binaryCode a) u ∧ y=encode (binaryCode a) v

def Adj (b : ℕ) (x y : List Bool) := D S a b x y ∨ D S a b y x

theorem encoded (b : ℕ) (x y : List Bool) :
    (acc (V a) x ∧ acc (V a) y ∧ acc (NoPadding.rejectPads (E S a q g b)) (zipPad x y)) ↔
      Adj S a b x y := by
  have hv (u) : acc (V a) (encode (binaryCode a) u) := (compiled_on_encoding ..).mpr rfl
  have he (u v) : acc (NoPadding.rejectPads (E S a q g b))
         (zipPad (encode (binaryCode a) u) (encode (binaryCode a) v)) ↔
         WideRaw S b u v ∨ WideRaw S b v u := by
    refine (NoPadding.padded_accept ..).trans ((compiled_same_length_edge a binaryAlphabet
      (binaryCode a) (rel S a q g b) u v).trans ?_)
    rw [raw_eq]
  constructor
  · rintro ⟨hx,hy,h⟩
    obtain ⟨u,_,rfl⟩ := (binary_vertex_image ..).mp hx
    obtain ⟨v,_,rfl⟩ := (binary_vertex_image ..).mp hy
    exact ((he u v).mp h).elim (fun p => .inl ⟨_,_,p,rfl,rfl⟩) (fun p => .inr ⟨_,_,p,rfl,rfl⟩)
  · rintro (⟨u,v,h,rfl,rfl⟩|⟨u,v,h,rfl,rfl⟩)
    · exact ⟨hv u,hv v,(he u v).mpr (.inl h)⟩
    · exact ⟨hv v,hv u,(he v u).mpr (.inr h)⟩

#print axioms binary_iff
#print axioms encoded
end WideBinary
