import FCAmbient

namespace FCComponents
open FCUniversal FCAmbient FCSlotDFA FCWordDFA FCRawSwitch FCSegments Machines
open FCGirth
variable {A Q G : Type} (D : FCKey.Setup A Q G)

def selected (p : List ℕ) (x : List Bool) : Prop :=
  acc (SerializedReductions.vertex (FCBinary.image (letters (atlas D)) (family D) (relation D) p)) x

def literal (s : Slot (Symbol A Q G)) := s.filterMap (column D)
theorem literal_reads (s : Slot (Symbol A Q G)) :
    literal D s = (reads s).map (alphabetIndex D.a) := by
  induction s with
  | nil => rfl
  | cons a x ih =>
    simp only [literal,List.filterMap_cons,column,reads,readKey,payload,FCSlotDFA.base,List.map_cons] at *
    cases ha : extract a.1.2.1 <;> simp [ha,ih]

theorem literal_pass (w : Duo (Symbol A Q G)) (h : Pass (atlas D) eligible w) :
    literal D (left w) = literal D (right w) := by
  rw [literal_reads,literal_reads,reads,reads]
  rcases h.2.2.2 with he|he
  · rw [he]
  · rw [same D _ _ he.1]

theorem recognized (p : List ℕ) (x : List Bool) :
    selected D p x ↔ ∃ xs, x = enc D (encode xs) ∧ xs ≠ [] ∧
    (∀ s ∈ xs, Good (atlas D) eligible s) ∧ ∀ s ∈ xs, literal D s = p := by
  letI := (dom (atlas D) eligible).tab.eq
  rw [selected,FCBinary.word_exact]
  constructor
  · rintro ⟨w,hw,rfl⟩
    rw [family,composed,dom_ok] at hw
    rcases hw with ⟨⟨xs,rfl,hn,hg⟩,hh⟩
    exact ⟨xs,rfl,hn,hg,(FCGuard.exactGuard ..).mp hh⟩
  · rintro ⟨xs,rfl,hn,hg,hh⟩
    refine ⟨encode xs,?_,rfl⟩
    rw [family,composed,dom_ok,FCGuard.exactGuard]
    exact ⟨⟨xs,rfl,hn,hg⟩,hh⟩

theorem disjoint {p q : List ℕ} {x : List Bool} (h : selected D p x) (h' : selected D q x) :
    p = q := by
  obtain ⟨xs,hx,hn,_,hp⟩ := (recognized D _ _).mp h
  obtain ⟨ys,hy,_,_,hq⟩ := (recognized D _ _).mp h'
  have hh : encode xs = encode ys := FixedBlocks.encode_injective _ _ _ (hx.symm.trans hy)
  obtain rfl := FCDisplay.encode_unique hh
  obtain ⟨s,hs⟩ := List.exists_mem_of_ne_nil xs hn
  exact (hp s hs).symm.trans (hq s hs)

theorem forward {p : List ℕ} {x y : List Bool} (h : selected D p x) (he : ambient D x y) :
    selected D p y := by
  obtain ⟨u,v,rfl,rfl,ws,rfl,rfl,hn,hp,_⟩ := (FCAmbient.exact D _ _).mp he
  obtain ⟨xs,hx,_,_,ht⟩ := (recognized D _ _).mp h
  have hu : encode (ws.map left) = encode xs := FixedBlocks.encode_injective _ _ _ hx
  rw [←FCDisplay.encode_unique hu] at ht
  apply (recognized D _ _).mpr
  refine ⟨ws.map right,rfl,by simpa using hn,?_,?_⟩
  · intro s hs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact (hp w hw).2.1
  · intro s hs
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hs
    exact (literal_pass D w (hp _ hw)).symm.trans (ht _ (List.mem_map_of_mem hw))

theorem whole_component (p : List ℕ) {x y : List Bool} {k : ℕ}
    (h : Walk (ambient D) k x y) : selected D p x ↔ selected D p y := by
  induction h with
  | nil => rfl
  | step _ he ih =>
    exact ih.trans ⟨fun hx => forward D hx he,fun hy => forward D hy ((simple D).2 _ _ he)⟩

open Turing.PartrecToTM2 A07Standard
def value : List Γ' → ℕ
  | [] => 0
  | Γ'.bit1 :: xs => value xs + value xs + 1
  | _ :: xs => value xs + value xs

theorem read_pos (p : PosNum) : value (trPosNum p) = (p : ℕ) := by
  induction p <;> simp [value,trPosNum, *, PosNum.cast_bit0,PosNum.cast_bit1]

theorem read_num (n : ℕ) : value (trNat n) = n := by
  have h : ∀ v : Num, value (trNum v) = (v : ℕ) := by
    intro v
    cases v <;> simp [trNum,value,read_pos,Num.cast_pos]
  simpa only [Num.to_of_nat] using h (n : Num)

theorem index_inj (g : Table TapeAlphabet) : Function.Injective (FCGuard.code g) := by
  intro m n h
  have he := PrimLiteral.mapAlpha_inj g h
  rw [FCStage.suffix_decode,FCStage.suffix_decode] at he
  have hi : Function.Injective topBit := by
    intro a b hh
    have hx := congrArg (fun t : TapeAlphabet => t.2 K'.main) hh
    simpa [topBit] using hx
  have hh := congrArg List.reverse (List.map_injective_iff.mpr hi he)
  simp only [List.reverse_reverse] at hh
  rw [←read_num m,←read_num n,hh]

theorem distinct_indices (M : FCKey.Setup TapeAlphabet Q G) {e f : ℕ}
    {k : ℕ} {x y : List Bool} (sx : selected M (FCGuard.code M.a e) x)
    (sy : selected M (FCGuard.code M.a f) y) (hw : Walk (ambient M) k x y) :
    e = f :=
  index_inj M.a (disjoint M ((whole_component M _ hw).mp sx) sy)

#print axioms recognized
#print axioms disjoint
#print axioms whole_component
#print axioms distinct_indices
end FCComponents
