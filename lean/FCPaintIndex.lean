import FCPaint

namespace FCPaintIndex
open Nat.Partrec (Code)
open Encodable Denumerable Machines SerializedReductions FCComplete FCPaint
set_option maxHeartbeats 450000

private def emptyD : PrimWire.Flat := (0,0,[],[])
private def tracks (n : ℕ) := (PrimParse.flatPair n).getD (emptyD,emptyD)
private def readWord (i : ℕ) := (decode (α:=List Bool) i).getD []
private def run (k n i : ℕ) := paint ((tracks n).1,(tracks n).2,k,readWord i)

private theorem run_prim (k : ℕ) : Primrec₂ (run k) := by
  have ht : Primrec tracks :=
    Primrec.option_getD.comp PrimParse.flatPair_prim (Primrec.const _)
  have hw : Primrec readWord :=
    Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  exact (paint_prim.comp ((Primrec.fst.comp (ht.comp Primrec.fst)).pair
    ((Primrec.snd.comp (ht.comp Primrec.fst)).pair
      ((Primrec.const k).pair (hw.comp Primrec.snd))))).to₂

/-- The promised program is a concrete Mathlib partial-recursive code, total even
on nonword inputs. Only the color-correctness assertion uses the graph promise. -/
def Supplied (g : GraphImage) (k c : ℕ) : Prop :=
  (∀ i, ∃ b < k, Code.eval (ofNat Code c) i = Part.some b) ∧
  ∃ f : List Bool → Fin k, properColor (vertex g) (edge g) f ∧
    ∀ w, Code.eval (ofNat Code c) (encode w) = Part.some (f w).val

def Layered (g : GraphImage) :=
  ∀ x y, acc (vertex g) x → acc (vertex g) y →
    acc (edge g) (zipPad x y) → x.length = y.length

theorem compiler (k : ℕ) :
    ∃ c : ℕ → ℕ, Primrec c ∧ Function.Injective c ∧
      ∀ n g, NatCodec.interpretGraph n = some g → Layered g → Proper g (k+1) →
        Supplied g (k+1) (c n) := by
  have hp : Partrec (fun z : ℕ => Part.some (run k z.unpair.1 z.unpair.2)) :=
    ((run_prim k).to_comp.partrec).comp Primrec.unpair.to_comp
  obtain ⟨d,hd⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp)
  let c (n : ℕ) := encode (Code.curry d n)
  refine ⟨c, Primrec.encode.comp (Code.curry_prim.comp (Primrec.const d) Primrec.id),
    fun _ _ h => (Code.curry_inj (Encodable.encode_injective h)).2,?_⟩
  intro n g hn hl hg
  have eq (i : ℕ) : Code.eval (ofNat Code (c n)) i = Part.some (run k n i) := by
    simp [c,Code.eval_curry,hd]
  constructor
  · exact fun i => ⟨_, Nat.mod_lt _ (Nat.succ_pos k), eq i⟩
  · refine ⟨_, FCPaint.proper g k hl hg,?_⟩
    intro w
    rw [eq]
    rw [PrimClique.graph_parse] at hn
    obtain ⟨⟨v,e⟩,he,rfl⟩ := Option.map_eq_some_iff.mp hn
    simp [run,readWord,tracks,he]
    rfl

theorem program_pair (k : ℕ) (f : ℕ → ℕ) (hf : Primrec f)
    (h : ∀ n, ∃ g, NatCodec.interpretGraph (f n) = some g ∧ Layered g ∧ Proper g (k+1)) :
    ∃ F : ℕ → ℕ × ℕ, Primrec F ∧ ∀ n, (F n).1 = f n ∧
      ∃ g, NatCodec.interpretGraph (F n).1 = some g ∧ Supplied g (k+1) (F n).2 := by
  obtain ⟨c,hc,_,hc'⟩ := compiler k
  refine ⟨fun n => (f n, c (f n)), hf.pair (hc.comp hf),?_⟩
  intro n
  obtain ⟨g,hn,hl,hg⟩ := h n
  exact ⟨rfl,g,hn,hc' _ _ hn hl hg⟩
#print axioms compiler
#print axioms program_pair

theorem code_of_prim {k : ℕ} (f : List Bool → Fin k) (hf : Primrec (fun w => (f w).val)) :
    ∃ c : ℕ, (∀ i, ∃ b < k, Code.eval (ofNat Code c) i = Part.some b) ∧
      ∀ w, Code.eval (ofNat Code c) (encode w) = Part.some (f w).val := by
  have hw : Primrec readWord := Primrec.option_getD.comp Primrec.decode (Primrec.const [])
  have hp : Partrec (fun z : ℕ => Part.some (f (readWord z)).val) :=
    (hf.comp hw).to_comp.partrec
  obtain ⟨d,hd⟩ := Code.exists_code.mp (Partrec.nat_iff.mp hp)
  refine ⟨encode d,?_,?_⟩
  · exact fun i => ⟨_,(f (readWord i)).isLt,by simp [hd]⟩
  · intro w; simp [hd,readWord]
#print axioms code_of_prim
end FCPaintIndex
