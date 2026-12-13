import FCTapeAdapter
import ScopeEnd
import RectangleExact
import PrimLiteral

namespace FCArc
open Machines FixedBlocks RawScanners
variable {A : Type} (a : Table A) (v : DFA A) (e : DFA (PadPair A))
abbrev W (A : Type) := List (A × A)
def fst (x : W A) := x.map Prod.fst
def snd (x : W A) := x.map Prod.snd

def LT : List A → List A → Prop
  | x::xs,y::ys => alphabetIndex a x < alphabetIndex a y ∨
      (alphabetIndex a x = alphabetIndex a y ∧ LT xs ys)
  | _,_ => False

theorem lt_ir (x : List A) : ¬ LT a x x := by
  induction x <;> simp_all [LT]

theorem order (x y : List A) (hl : x.length = y.length) (hn : x ≠ y) :
    LT a x y ∨ LT a y x := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons x xs ih =>
    cases y with
    | nil => simp at hl
    | cons y ys =>
      simp only [LT]
      rcases Nat.lt_trichotomy (alphabetIndex a x) (alphabetIndex a y) with h|h|h
      · exact Or.inl (Or.inl h)
      · have he := PrimLiteral.alphaInjective a x y h
        have hne : xs ≠ ys := by rintro rfl; exact hn (by rw [he])
        exact (ih ys (by simpa using hl) hne).imp (fun l => .inr ⟨h,l⟩) (fun l => .inr ⟨h.symm,l⟩)
      · exact Or.inr (Or.inl h)

def lex : DFA (A × A) :=
  ⟨Option Bool,optionTable Machines.boolTable,none,fun s p => match s with
    | some b => some b
    | none => if alphabetIndex a p.1 = alphabetIndex a p.2 then none
      else some (decide (alphabetIndex a p.1 < alphabetIndex a p.2)),
    fun s => s.getD false⟩

theorem lex_ok (x : W A) : acc (lex a) x ↔ LT a (fst x) (snd x) := by
  have lock (l : W A) (b : Bool) : l.foldl (lex a).step (some b) = some b := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  induction x with
  | nil => simp [acc,lex,fst,snd,LT]
  | cons p l ih =>
    change (lex a).out (l.foldl (lex a).step ((lex a).step none p)) = true ↔
      LT a (p.1 :: fst l) (p.2 :: snd l)
    rw [LT]
    by_cases h : alphabetIndex a p.1 = alphabetIndex a p.2
    · rw [show (lex a).step none p = none by simp [lex,h]]
      simpa only [h,lt_self_iff_false,true_and,false_or] using ih
    · rw [show (lex a).step none p = some (decide (alphabetIndex a p.1 < alphabetIndex a p.2))
        by simp [lex,h],lock]
      simp [h,lex]

def arc := conj (BC73Raw.leftDFA v) (conj (BC73Raw.rightDFA v)
   (conj (lex a) (preMap e (fun p => (some p.1,some p.2)))))

def Oriented (u w : List A) :=
  acc v u ∧ acc v w ∧ LT a u w ∧ acc e (zipPad u w)

theorem endpoints (x : W A) : (fst x).length = (snd x).length := by simp [fst,snd]

theorem arc_ok (x : W A) : acc (arc a v e) x ↔ Oriented a v e (fst x) (snd x) := by
  have hp : x.map (fun p => (some p.1,some p.2)) = zipPad (fst x) (snd x) := by
    rw [←FCTapeAdapter.unpad _ _ (endpoints x)]
    exact congrArg (List.map _) (List.zip_of_prod rfl rfl)
  rw [arc,both,BC73Raw.left_ok,both,BC73Raw.right_ok,both,lex_ok,preMap_ok,hp]
  rfl

def link := RawAssembly.either
  (preMap (FCRawSwitch.eqDFA a) (fun p : (A × A) × (A × A) => (p.1.2,p.2.1)))
  (preMap (FCRawSwitch.eqDFA a) (fun p : (A × A) × (A × A) => (p.1.1,p.2.2)))

theorem link_ok (x y : W A) :
    sameLengthEdge (link a) x y ↔ snd x = fst y ∨ fst x = snd y := by
  rw [sameLengthEdge,link,RawAssembly.either_ok,preMap_ok,preMap_ok,
    BC73Raw.map_zip_pair Prod.snd Prod.fst,BC73Raw.map_zip_pair Prod.fst Prod.snd]
  have aux (hl : x.length = y.length) :
      (acc (FCRawSwitch.eqDFA a) ((snd x).zip (fst y)) ∨ acc (FCRawSwitch.eqDFA a) ((fst x).zip (snd y))) ↔
         (snd x = fst y ∨ fst x = snd y) := by
    rw [FCRawSwitch.eq_ok _ _ _ (by simp [fst,snd,hl]),FCRawSwitch.eq_ok _ _ _ (by simp [fst,snd,hl])]
  constructor
  · rintro ⟨hl,h⟩; exact (aux hl).mp h
  · intro h
    have hl : x.length = y.length := by
      rcases h with he|he <;> simpa [fst,snd] using congrArg List.length he
    exact ⟨hl,(aux hl).mpr h⟩

def V := binaryD (Machines.prod a a) (arc a v e)
def E := NoPadding.rejectPads (binaryE (Machines.prod a a) (link a))
def bits := encode (binaryCode (Machines.prod a a))

theorem vert (b : List Bool) : acc (V a v e) b ↔ ∃ x, acc (arc a v e) x ∧ b = bits a x :=
  binary_vertex_image ..

theorem exactE (x y : W A) :
    acc (E a) (zipPad (bits a x) (bits a y)) ↔ snd x = fst y ∨ fst x = snd y :=
  (NoPadding.padded_accept ..).trans ((compiled_same_length_edge ..).trans (link_ok _ x y))

def Equal (v : DFA A) (e : DFA (PadPair A)) :=
  ∀ x y, acc v x → acc v y → acc e (zipPad x y) → x.length = y.length

theorem binary_simple : ScopeEnd.simpleOn (V a v e) (E a) := by
  constructor
  · intro b hb h
    obtain ⟨x,hx,rfl⟩ := (vert ..).mp hb
    have hl := ((arc_ok ..).mp hx).2.2.1
    rcases (exactE ..).mp h with he|he <;> rw [he] at hl <;> exact lt_ir _ _ hl
  · intro b c hb hc
    obtain ⟨x,hx,rfl⟩ := (vert ..).mp hb
    obtain ⟨y,hy,rfl⟩ := (vert ..).mp hc
    rw [exactE,exactE]
    exact ⟨fun h => h.symm.imp Eq.symm Eq.symm,fun h => h.symm.imp Eq.symm Eq.symm⟩

theorem binary_equal : Equal (V a v e) (E a) :=
  fun _ _ _ _ h => ((NoPadding.padded_accept ..).mp h).1
end FCArc
