import Mathlib.Computability.Partrec
import RawOverlap
import PrimLiteral

namespace PrimRowWidth

/-- Finite wire values 0..a-1; choose a = 1 + source-alphabet size to represent Option letters. -/
def prependAll (p : List (List Nat) × Nat) : List (List Nat) :=
  p.1.map (p.2 :: ·)

def grow (p : Nat × List (List Nat)) : List (List Nat) :=
  (List.range p.1).flatMap fun x => prependAll (p.2,x)

def payload (p : Nat × Nat) : List (List Nat) :=
  Nat.rec [[]] (fun _ prev => grow (p.1,prev)) p.2

theorem prefix_prim : Primrec prependAll := by
  unfold prependAll
  exact Primrec.list_map Primrec.fst
    ((Primrec.list_cons.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂)

theorem grow_prim : Primrec grow := by
  unfold grow
  exact Primrec.list_flatMap (Primrec.list_range.comp Primrec.fst)
    ((prefix_prim.comp ((Primrec.snd.comp Primrec.fst).pair Primrec.snd)).to₂)

theorem payload_prim : Primrec payload := by
  unfold payload
  exact Primrec.nat_rec' Primrec.snd (Primrec.const [[]])
    (grow_prim.comp ((Primrec.fst.comp Primrec.fst).pair (Primrec.snd.comp Primrec.snd))).to₂

theorem payload_exact (a b : Nat) (xs : List Nat) :
    xs ∈ payload (a,b) ↔ xs.length = b ∧ ∀ x ∈ xs, x < a := by
  induction b generalizing xs with
  | zero => cases xs <;> simp [payload]
  | succ b ih =>
    cases xs with
    | nil => simp [payload,grow,prependAll,List.mem_flatMap]
    | cons x xs =>
      change x::xs ∈ grow (a,payload (a,b)) ↔ _
      simp [grow,prependAll,List.mem_flatMap,List.mem_map,ih,and_left_comm,and_comm,forall_eq_or_imp]

/-- Encoded letters: tags 0/1/2 are blank, start, stop; tag 3 holds payload and clock bit. -/
abbrev RowLetter := Nat × List Nat × Bool

def twoClocks (p : List Nat) : List RowLetter := [(3,p,false),(3,p,true)]

def rowAlphabet (p : Nat × Nat) : List RowLetter :=
  [(0,[],false),(1,[],false),(2,[],false)] ++ (payload p).flatMap twoClocks

theorem twoClocks_prim : Primrec twoClocks := by
  unfold twoClocks
  have row (t : Bool) : Primrec (fun p : List Nat => (3,p,t)) :=
    (Primrec.const (3 : Nat)).pair (Primrec.id.pair (Primrec.const t))
  exact Primrec.list_cons.comp (row false) (Primrec.list_cons.comp (row true) (Primrec.const []))

theorem rowAlphabet_prim : Primrec rowAlphabet := by
  unfold rowAlphabet
  exact Primrec.list_append.comp (Primrec.const _) (Primrec.list_flatMap payload_prim
    (twoClocks_prim.comp Primrec.snd).to₂)

theorem rowAlphabet_exact (a b tag : Nat) (xs : List Nat) (clk : Bool) :
    (tag,xs,clk) ∈ rowAlphabet (a,b) ↔
      (tag ≤ 2 ∧ xs=[] ∧ clk=false) ∨ (tag=3 ∧ xs.length=b ∧ ∀ x ∈ xs,x<a) := by
  rw [rowAlphabet,List.mem_append]
  constructor
  · rintro (h|h)
    · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
      rcases h with h|h|h <;> exact Or.inl ⟨by omega,h.2⟩
    · obtain ⟨p,hp,hr⟩ := List.mem_flatMap.mp h
      have he : tag=3 ∧ xs=p := by
        cases clk <;> simpa [twoClocks] using hr
      exact Or.inr ⟨he.1,he.2.symm ▸ (payload_exact _ _ _).mp hp⟩
  · rintro (⟨htag,rfl,rfl⟩|⟨rfl,hz,hx⟩)
    · left
      have h : tag=0 ∨ tag=1 ∨ tag=2 := by omega
      rcases h with rfl|rfl|rfl <;> simp
    · right
      apply List.mem_flatMap.mpr
      exact ⟨xs,(payload_exact _ _ _).mpr ⟨hz,hx⟩,by cases clk <;> simp [twoClocks]⟩

open Machines RawHistory

def optionTag (a : Table A) : Option A → Nat
  | none => 0
  | some x => alphabetIndex a x + 1

def typedRow (a : Table A) : RowSymbol A b → RowLetter
  | .blank => (0,[],false)
  | .start => (1,[],false)
  | .stop => (2,[],false)
  | .data xs clk => (3,List.ofFn fun i => optionTag a (xs i),clk)

theorem optionTag_bound (a : Table A) (x : Option A) : optionTag a x < a.values.length+1 := by
  cases x with
  | none => simp [optionTag]
  | some y => exact Nat.succ_lt_succ (PrimLiteral.alphaBound a y)

theorem optionTag_injective (a : Table A) {x y : Option A} (h : optionTag a x = optionTag a y) : x=y := by
  cases x <;> cases y <;> simp [optionTag] at h ⊢
  exact PrimLiteral.alphaInjective a _ _ h

theorem typedRow_mem (a : Table A) (r : RowSymbol A b) :
    typedRow a r ∈ rowAlphabet (a.values.length+1,b) := by
  cases r with
  | blank => simp [typedRow,rowAlphabet]
  | start => simp [typedRow,rowAlphabet]
  | stop => simp [typedRow,rowAlphabet]
  | data f clk =>
    apply (rowAlphabet_exact ..).mpr
    right
    refine ⟨rfl,by simp,?_⟩
    intro x hx
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    exact optionTag_bound a (f i)

theorem typedRow_injective (a : Table A) {x y : RowSymbol A b}
    (h : typedRow a x = typedRow a y) : x=y := by
  cases x <;> cases y <;> simp [typedRow] at h ⊢
  rename_i f c g d
  refine ⟨?_,h.2⟩
  funext i
  apply optionTag_injective a
  exact congrFun h.1 i

def decodeOption (a : Table A) : Nat → Option A
  | 0 => none
  | n+1 => a.values[n]?

theorem option_roundtrip (a : Table A) (nd : a.values.Nodup) (z : Nat)
    (hz : z < a.values.length+1) : optionTag a (decodeOption a z) = z := by
  cases z with
  | zero => rfl
  | succ n =>
    have hn : n < a.values.length := Nat.lt_of_succ_lt_succ hz
    change optionTag a (a.values[n]?) = n+1
    rw [List.getElem?_eq_getElem hn]
    unfold optionTag alphabetIndex
    letI := a.eq
    simp [List.idxOf_getElem nd n hn]

theorem typedRow_surj (a : Table A) (nd : a.values.Nodup) (r : RowLetter)
    (hr : r ∈ rowAlphabet (a.values.length+1,b)) : ∃ x : RowSymbol A b, typedRow a x = r := by
  obtain ⟨tag,xs,clk⟩ := r
  rcases (rowAlphabet_exact ..).mp hr with ⟨ht,rfl,rfl⟩ | ⟨rfl,hx,hm⟩
  · have h : tag=0 ∨ tag=1 ∨ tag=2 := by omega
    rcases h with rfl|rfl|rfl
    · exact ⟨.blank,rfl⟩
    · exact ⟨.start,rfl⟩
    · exact ⟨.stop,rfl⟩
  · let pl := fun i : Fin b => decodeOption a (xs[i.val]?.getD 0)
    refine ⟨.data pl clk,?_⟩
    have hv : List.ofFn (fun i => optionTag a (pl i)) = xs := by
      apply List.ext_getElem
      · simp [hx]
      · intro i hl hr
        simp only [List.getElem_ofFn]
        unfold pl
        rw [List.getElem?_eq_getElem hr,Option.getD_some]
        exact option_roundtrip a nd _ (hm _ (List.getElem_mem hr))
    simp [typedRow,hv]

def taggedPair (v : Nat × Nat) : Option (Nat × Nat) :=
  if v.1 = 0 ∧ v.2 = 0 then none else some v

def column (p : (List Nat × List Nat) × Nat) : Option (Nat × Nat) :=
  taggedPair (p.1.2[p.2]?.getD 0,p.1.1[p.2]?.getD 0)

def overlapCols (p : List Nat × List Nat) : List (Nat × Nat) :=
  (List.range (min p.1.length p.2.length)).filterMap fun i => column (p,i)

def wireOverlap (p : RowLetter × RowLetter) : List (Nat × Nat) :=
  if p.1.1 = 3 ∧ p.2.1 = 3 then overlapCols (p.1.2.1,p.2.2.1) else []

theorem taggedPair_prim : Primrec taggedPair := by
  unfold taggedPair
  exact Primrec.ite ((Primrec.eq.comp Primrec.fst (Primrec.const 0)).and
    (Primrec.eq.comp Primrec.snd (Primrec.const 0))) (Primrec.const none)
    (Primrec.option_some_iff.mpr Primrec.id)

theorem column_prim : Primrec column := by
  unfold column
  apply taggedPair_prim.comp
  exact (Primrec.list_getD 0 |>.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).pair
    ((Primrec.list_getD 0).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

theorem overlapCols_prim : Primrec overlapCols := by
  unfold overlapCols
  exact Primrec.listFilterMap (Primrec.list_range.comp (Primrec.nat_min.comp
    (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd))) column_prim.to₂

theorem wireOverlap_prim : Primrec wireOverlap := by
  unfold wireOverlap
  exact Primrec.ite
    ((Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 3)).and
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 3)))
    (overlapCols_prim.comp ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
    (Primrec.const [])

theorem wireOverlap_correct (a : Table A) (x y : RowSymbol A b) :
    wireOverlap (typedRow a x,typedRow a y) =
      (RawOverlap.unpackPair (x,y)).map (fun p => (optionTag a p.1,optionTag a p.2)) := by
  cases x <;> cases y <;> simp [wireOverlap,typedRow,RawOverlap.unpackPair]
  rename_i x cx y cy
  unfold overlapCols
  simp only [List.length_ofFn,min_self]
  rw [← List.map_coe_finRange,List.filterMap_map,List.map_filterMap]
  apply List.filterMap_congr
  intro i _
  have hi : i.val < b := i.isLt
  simp only [Function.comp_apply,column,List.getElem?_ofFn,hi,dif_pos,if_pos,Option.getD_some]
  cases hx : x i <;> cases hy : y i <;> simp [taggedPair,hx,hy,optionTag]

#print axioms wireOverlap_prim
#print axioms wireOverlap_correct
#print axioms typedRow_mem
#print axioms typedRow_injective
#print axioms typedRow_surj
#print axioms payload_prim
#print axioms payload_exact
#print axioms rowAlphabet_prim
#print axioms rowAlphabet_exact
end PrimRowWidth
