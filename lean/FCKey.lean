import FCTapeAdapter
import FCAssemble
import RawAssembly
namespace FCKey
open FCTapeAdapter TapePatterns Machines RawAssembly

inductive Tag (A : Type) where
  | head | mark | delim | pad | data (v : A)
deriving DecidableEq
variable {A Q G : Type}

def alphabet (T : Table A) : Table (Tag A) := by
  letI := T.eq
  exact ⟨[.head,.mark,.delim,.pad] ++ T.values.map Tag.data, by
    intro x
    cases x <;> simp [T.all],inferInstance⟩

def marks : Tag A → Bool | .mark => true | _ => false

def count (w : List (Tag A)) : ℕ := (w.filter marks).length

def key (s : List A) (n b : ℕ) : List (Tag A) :=
  .head :: (List.replicate n .mark ++ .delim :: (s.map Tag.data ++ List.replicate b .pad))

theorem keyCount (s : List A) (n b : ℕ) : count (key s n b) = n := by
  have h : (s.map Tag.data).filter marks = [] := by
    induction s with
    | nil => rfl
    | cons x xs ih => simp [marks,ih]
  have hm : (List.replicate n (.mark : Tag A)).filter marks = List.replicate n .mark := by
    induction n <;> simp_all [List.replicate_succ,marks]
  have hb : (List.replicate b (.pad : Tag A)).filter marks = [] := by
    induction b <;> simp_all [List.replicate_succ,marks]
  simp [count,key,List.filter_append,h,hm,hb,marks]

theorem keyLength (s : List A) (n b : ℕ) : (key s n b).length = n+s.length+2+b := by
  simp [key]; omega

def repeatDFA (T : Table A) (a : A) : DFA A :=
  letI := T.eq
  allBy (fun x => decide (x=a))

theorem repeat_ok (T : Table A) (a : A) (w : List A) :
    acc (repeatDFA T a) w ↔ ∃ n, w = List.replicate n a := by
  simp only [repeatDFA,allBy_correct,decide_eq_true_eq]
  constructor
  · exact fun h => ⟨w.length,List.eq_replicate_iff.mpr ⟨rfl,h⟩⟩
  · rintro ⟨n,h⟩
    exact (List.eq_replicate_iff.mp h).2

def keys (T : Table A) (s : List A) : DFA (Tag A) :=
  let t := alphabet T
  cat (wordDFA t [.head,.mark]) (cat (repeatDFA t .mark)
    (cat (wordDFA t (.delim :: s.map Tag.data)) (repeatDFA t .pad)))

theorem keys_ok (T : Table A) (s : List A) (w : List (Tag A)) :
    acc (keys T s) w ↔ ∃ n b, 0 < n ∧ w = key s n b := by
  simp only [keys,cat_ok,exactWord,repeat_ok]
  constructor
  · rintro ⟨_,_,rfl,rfl,_,_,rfl,⟨j,rfl⟩,_,_,rfl,rfl,⟨b,rfl⟩⟩
    exact ⟨j+1,b,Nat.succ_pos _, by simp [key,List.replicate_succ]⟩
  · rintro ⟨n,b,hn,rfl⟩
    cases n with
    | zero => omega
    | succ j =>
      refine ⟨[.head,.mark],_,?_,rfl,List.replicate j .mark,_,rfl,⟨j,rfl⟩,
        .delim :: s.map Tag.data,List.replicate b .pad,rfl,rfl,⟨b,rfl⟩⟩
      simp [key,List.replicate_succ]

structure Setup (A Q G : Type) where
  a : Table A
  q : Table Q
  g : Table G
  m : Tape.Machine Q G
  s : List A
  h : G
  bit : G
  sep : G
  read : A → G
  live : m.act m.start h ≠ none

variable (D : Setup A Q G)

def graph : Tag A → Symbol Q G
  | .head => .inr (D.m.start,D.h)
  | .mark => .inl D.bit
  | .delim => .inl D.sep
  | .pad => .inl D.m.blank
  | .data x => .inl (D.read x)

def first : DFA (Cell (Tag A) Q G) :=
  letI := (symbolAlphabet D.q D.g).eq
  allBy (fun x => decide (x.2 = graph D x.1))

def input : Input (Tag A) Q G :=
  ⟨alphabet D.a,D.q,D.g,D.m,keys D.a D.s,first D,count⟩

theorem first_ok (i : Key (input D)) (x : State (input D) i) :
    acc (input D).first (name (input D) i x) ↔ Tape.encode x.val = i.val.map (graph D) := by
  let w := name (input D) i x
  have hh : acc (first D) w ↔ w.map Prod.snd = (w.map Prod.fst).map (graph D) := by
    simp only [first,allBy_correct,decide_eq_true_eq,List.map_map]
    rw [List.map_inj_left]
    rfl
  rw [show (input D).first = first D by rfl,hh,FCTapeAdapter.snd,FCTapeAdapter.fst]

def base (n : ℕ) : Tape.Config Q G :=
  ⟨[],D.m.start,D.h,List.replicate n D.bit ++ D.sep :: D.s.map D.read⟩

theorem pad_code (n b : ℕ) :
    Tape.encode (FCWidth.pad D.m (base D n) b) = (key D.s n b).map (graph D) := by
  simp [FCWidth.pad,Tape.encode,base,key,graph,List.map_replicate,List.map_map,Function.comp_def]

theorem base_width (n b : ℕ) :
    Tape.width (FCWidth.pad D.m (base D n) b) = (key D.s n b).length := by
  rw [←Tape.len,pad_code,List.length_map]

theorem canonical (i : Key (input D)) :
    ∃ x : State (input D) i, Tape.encode x.val = i.val.map (graph D) ∧
      D.m.act x.val.q x.val.head ≠ none := by
  obtain ⟨n,b,_,hi⟩ := (keys_ok D.a D.s i.val).mp i.property
  exact ⟨⟨FCWidth.pad D.m (base D n) b,(base_width D n b).trans (by rw [hi])⟩,
    (pad_code D n b).trans (by rw [hi]),D.live⟩

noncomputable def init : Init (input D) where
  state i := Classical.choose (canonical D i)
  ok := by
    intro i x
    rw [first_ok]
    have h₁ := (Classical.choose_spec (canonical D i)).1
    constructor
    · intro h
      have he := congrArg (Tape.decodeAux []) (h.trans h₁.symm)
      rw [Tape.recover,Tape.recover] at he
      exact Subtype.ext (Option.some.inj he)
    · rintro rfl
      exact h₁
  live i := (Classical.choose_spec (canonical D i)).2

theorem init_eq (i : Key (input D)) (n b : ℕ) (hi : i.val = key D.s n b) :
    ((init D).state i).val = FCWidth.pad D.m (base D n) b := by
  have he := (first_ok D i ((init D).state i)).mp (((init D).ok _ _).mpr rfl)
  have he := he.trans ((congrArg (List.map (graph D)) hi).trans (pad_code D n b).symm)
  have h := congrArg (Tape.decodeAux []) he
  rw [Tape.recover,Tape.recover] at h
  exact Option.some.inj h
end FCKey
#print axioms FCKey.keys_ok
#print axioms FCKey.init_eq
