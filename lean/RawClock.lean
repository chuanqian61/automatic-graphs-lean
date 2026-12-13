import RawLevel
import FixedBlocks
namespace RawClock
open RawLevel RawAssembly RawDegree Machines
variable {Q G : Type}

def single (x : A) := star (TapePatterns.wordDFA ab [x])
def tick := cat (single yes) (cat (TapePatterns.wordDFA ab [extra]) (single no))
def clockWord (k l : Nat) := List.replicate k yes ++ [extra] ++ List.replicate l no

theorem single_ok (x : A) (w : List A) :
    acc (single x) w ↔ ∃ n, w=List.replicate n x := by
  rw [single,star_ok]
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0,rfl⟩
    | snoc _ _ h ih =>
      obtain ⟨n,rfl⟩ := ih
      exact ⟨n+1,by rw [(TapePatterns.exactWord ..).mp h,RawEnds.rep_add];rfl⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [RawEnds.rep_add n 1]
      exact .snoc ih (by simp) ((TapePatterns.exactWord ..).mpr rfl)

theorem tick_shape (w : List A) : acc tick w ↔ ∃ k l, w=clockWord k l := by
  simp only [tick,cat_ok,single_ok,TapePatterns.exactWord]
  constructor
  · rintro ⟨_,_,rfl,⟨k,rfl⟩,_,_,rfl,rfl,⟨l,rfl⟩⟩
    exact ⟨k,l,by simp [clockWord]⟩
  · rintro ⟨k,l,rfl⟩
    rw [clockWord,List.append_assoc]
    exact ⟨_,_,rfl,⟨k,rfl⟩,_,_,rfl,rfl,⟨l,rfl⟩⟩

theorem higher (k l n : Nat) (hn : n=k+1+l) :
    (clockWord k l).map Prod.fst = RawLevel.unary n k ∧
    (clockWord k l).map Prod.snd = RawLevel.unary n (k+1) := by
  rw [RawLevel.unary,RawLevel.unary,RawOverlap.unary_width _ _ (by omega),
    RawOverlap.unary_width _ _ (by omega),show n-k=1+l by omega,show n-(k+1)=l by omega,
    RawEnds.rep_add 1 l,RawEnds.rep_add k 1]
  simp [clockWord,yes,no,extra,List.map_replicate,List.append_assoc]

theorem tick_ok (w : List (Bool × Bool)) : acc tick w ↔
    ∃ k, k<w.length ∧ w.map Prod.fst = RawLevel.unary w.length k ∧
      w.map Prod.snd = RawLevel.unary w.length (k+1) := by
  rw [tick_shape]
  constructor
  · rintro ⟨k,l,rfl⟩
    have h : (clockWord k l).length=k+1+l := by simp [clockWord];omega
    exact ⟨k,by omega,higher k l _ h⟩
  · rintro ⟨k,h,hu,hv⟩
    have hh := higher k (w.length-(k+1)) w.length (by omega)
    exact ⟨k,_,projections _ _ (hu.trans hh.1.symm) (hv.trans hh.2.symm)⟩

def letters (q : Table Q) (g : Table G) : Table (Column Q G) :=
  prod (FixedBlocks.optional (TapePatterns.symbolAlphabet q g))
    (prod (FixedBlocks.optional (prod q (prod g (prod boolTable boolTable))))
      (prod boolTable boolTable))

def phaseTag : RevTape.Phase → Fin 5
  | .up => 0
  | .a => 1
  | .b => 2
  | .c => 3
  | .down => 4

def tag : Symbol Q G → Option (Option (Fin 5 ⊕ Column Q G))
  | .blank => none
  | .head p => some (some (.inl (phaseTag p)))
  | .data c => some (some (.inr c))
  | .stop => some none

theorem tag_inj : ∀ {x y : Symbol Q G}, tag x = tag y → x=y := by
  intro x y h
  cases x <;> cases y <;> simp_all [tag]
  rename_i p q
  cases p <;> cases q <;> first | rfl | contradiction

def alphabet (q : Table Q) (g : Table G) : Table (Symbol Q G) := by
  let c := letters q g
  letI := c.eq
  refine ⟨[.blank,.head .up,.head .a,.head .b,.head .c,.head .down,.stop] ++ c.values.map Symbol.data,?_,?_⟩
  · intro a
    cases a with
    | head p => cases p <;> simp
    | data d => exact List.mem_append_right _ (List.mem_map.mpr ⟨d,c.all d,rfl⟩)
    | _ => simp
  · intro x y
    exact if h : tag x=tag y then isTrue (tag_inj h) else isFalse (fun e => h (congrArg tag e))

#print axioms tick_ok
#print axioms alphabet
end RawClock
