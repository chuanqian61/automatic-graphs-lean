import PortsMerge
import RevHalt

namespace FixedSource
open A07Standard RevTape RawDegree LinearDegree Machines
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)
abbrev LayoutQ (Q : Type) := Layout (FoldedTape.State Q) (FoldedTape.Cell TapeAlphabet)

def wide (p : Phase) (b z : ℕ) : Row Q :=
  ⟨(p,RevTape.empty (seed S b)),(match p with | .down => b+z+5 | _ => 0),b+z+7⟩
def anyZ (r : Row Q) : Prop := ∃ b z, r = wide S .down b z
def trueI (b : ℕ) (r : Row Q) : Prop := ∃ z, r = wide S .up b z
def weak (x : Row Q) := 2 ≤ x.size ∧ 2*x.payload.2.level+4 ≤ x.size-2 ∧
    x.payload.2.stack.length ≤ x.size-2 ∧ Tape.width x.payload.2.state ≤ x.size-2 ∧ x.tick ≤ x.size-2
def admissible (x : LayoutQ Q) := x.data ≠ [] ∧ ∀ r ∈ x.data, weak r
abbrev rules := LinearDegree.original (tape S) (seed S 0)
inductive Batch : List (Row Q) → List (Row Q) → Prop
  | nil : Batch [] []
  | cons {x y z xs ys} : anyZ S x → anyZ S y → anyZ S z →
      z.payload=x.payload → z.size=x.size+y.size → Batch xs ys → Batch (x::y::xs) (z::ys)

inductive WideMerge (b : ℕ) : LayoutQ Q → LayoutQ Q → Prop
  | pack (a : ℕ) (u z t : Row Q) (xs ys ts bs : List (Row Q)) :
      trueI S b u → anyZ S z → anyZ S t → (∀ r ∈ u::xs, ¬anyZ S r) →
      Joint (rules S) (xs++[z]) ys → Batch S ts bs →
      WideMerge b ⟨a,(u::xs)++z::t::ts,0⟩ ⟨a+u.size,ys++t::bs,0⟩

def WideRaw (b : ℕ) (x y : List (Sym Q)) :=
  ∃ u v, WideMerge S b u v ∧ x=RawDegree.encode u ∧ y=RawDegree.encode v

theorem good_weak {x : Row Q} (h : good x) : weak x := by
  obtain ⟨n,hs,⟨hl,hy,hw⟩,ht⟩ := h
  unfold weak;omega

theorem wide_weak (p : Phase) (b z : ℕ) : weak (wide S p b z) := by
  cases p <;> simp [weak,wide,RevTape.empty,width] <;> omega

theorem anyZ_weak {x : Row Q} (h : anyZ S x) : weak x := by
  obtain ⟨_,_,rfl⟩ := h; exact wide_weak ..

theorem trueI_weak {b : ℕ} {x : Row Q} (h : trueI S b x) : weak x := by
  obtain ⟨_,rfl⟩ := h; exact wide_weak ..

theorem wide_shape (p : Phase) (t : Bool) (b z : ℕ) (h : t = decide (phaseCode p=4)) :
    row (wide S p b z) = header S p t b (z+1) := by
  let f := wide S p b z
  have e : (cols f).map Symbol.data = (List.range (4+b+(z+1))).map (indexed S t b) := by
    rw [cols,List.map_map,show f.size-2=4+b+(z+1) by change b+z+7-2=_;omega]
    apply List.map_congr_left
    intro i hi
    have hh : i<b+z+5 := by have := List.mem_range.mp hi;omega
    cases p <;> simp [phaseCode] at h <;> subst t <;>
      simp [Function.comp_def,col,f,wide,RevTape.empty,indexed,word_shape,hh]
  change row f = _
  rw [RawDegree.row,e,index_data]
  rfl

theorem wide_terminal (b z : ℕ) : row (wide S .down b z) = terminal S b z :=
  wide_shape S _ true b z rfl
theorem wide_header (b z : ℕ) : row (wide S .up b z) = header S .up false b (z+1) :=
  wide_shape S _ false b z rfl

end FixedSource
