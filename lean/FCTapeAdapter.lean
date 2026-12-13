import FCWidth
import FCSwitchBridge

namespace FCTapeAdapter
open Machines TapePatterns RawScanners
variable {Q G P : Type}

abbrev Cell (P Q G : Type) := P × Symbol Q G

/-- No user-supplied step, key, configuration or acceptance machines. -/
structure Input (P Q G : Type) where
  p : Table P
  q : Table Q
  g : Table G
  m : Tape.Machine Q G
  keys : DFA P
  first : DFA (Cell P Q G)
  count : List P → ℕ

def halt (m : Tape.Machine Q G) : Symbol Q G → Bool
  | .inl _ => true
  | .inr (q,g) => (m.act q g).isNone

theorem halt_exact (m : Tape.Machine Q G) (c : Tape.Config Q G) :
    acc (allBy (halt m)) (Tape.encode c) ↔ m.act c.q c.head = none := by
  rw [allBy_correct]
  constructor
  · intro h
    exact Option.isNone_iff_eq_none.mp (h (.inr (c.q,c.head)) (by simp [Tape.encode]))
  · intro h a ha
    simp only [Tape.encode,List.mem_append,List.mem_cons,List.mem_map] at ha
    rcases ha with ⟨_,_,rfl⟩|rfl|⟨_,_,rfl⟩
    · rfl
    · exact Option.isNone_iff_eq_none.mpr h
    · rfl

theorem unpad {A : Type} (x y : List A) (h : x.length = y.length) :
    (x.zip y).map (fun p => (some p.1,some p.2)) = zipPad x y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all [zipPad]
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.zip_cons_cons,List.map_cons,zipPad,ih y h]

variable (D : Input P Q G)
abbrev Key := {w : List P // acc D.keys w}
abbrev State (i : Key D) := {c : Tape.Config Q G // Tape.width c = i.val.length}
def name (i : Key D) (x : State D i) := i.val.zip (Tape.encode x.val)

theorem fst (i : Key D) (x : State D i) : (name D i x).map Prod.fst = i.val :=
  List.map_fst_zip (by rw [Tape.len,x.property])

theorem snd (i : Key D) (x : State D i) : (name D i x).map Prod.snd = Tape.encode x.val :=
  List.map_snd_zip (by rw [Tape.len,x.property])

theorem len (i : Key D) (x : State D i) : (name D i x).length = i.val.length := by
  rw [← List.length_map (f := Prod.fst), fst]

/-- The only machine-specific language remaining is the initial tape. -/
structure Init where
  state : (i : Key D) → State D i
  ok : ∀ i x, acc D.first (name D i x) ↔ x = state i
  live : ∀ i, D.m.act (state i).val.q (state i).val.head ≠ none

def source : FCRawSwitch.Source (Cell P Q G) where
  tab := Machines.prod D.p (symbolAlphabet D.q D.g)
  cfg := conj (preMap D.keys Prod.fst) (preMap (configDFA D.q D.g) Prod.snd)
  init := D.first
  accept := preMap (allBy (halt D.m)) Prod.snd
  key := preMap (FCRawSwitch.eqDFA D.p) (fun p => (p.1.1,p.2.1))
  step := preMap (stepDFA D.q D.g D.m) (fun p => (some p.1.2,some p.2.2))

theorem configs (w : List (Cell P Q G)) :
    acc (source D).cfg w ↔ ∃ i x, name D i x = w := by
  simp only [source,both,preMap_ok,configuration_word]
  constructor
  · rintro ⟨hk,c,hc⟩
    have hw : Tape.width c = (w.map Prod.fst).length := by
      rw [←Tape.len,←hc,List.length_map,List.length_map]
    exact ⟨⟨_,hk⟩,⟨c,hw⟩,(List.zip_of_prod rfl hc).symm⟩
  · rintro ⟨i,x,rfl⟩
    rw [fst,snd]
    exact ⟨i.property,_,rfl⟩

theorem keyExact (i j : Key D) (x : State D i) (y : State D j) :
    FCRawSwitch.Same (source D) (name D i x) (name D j y) ↔ i = j := by
  unfold FCRawSwitch.Same
  have hpair : ((name D i x).zip (name D j y)).map (fun p => (p.1.1,p.2.1)) = i.val.zip j.val :=
    (BC73Raw.map_zip_pair Prod.fst Prod.fst _ _).trans (by rw [fst,fst])
  simp only [source,preMap_ok,hpair,len]
  constructor
  · rintro ⟨h,he⟩
    exact Subtype.ext ((FCRawSwitch.eq_ok _ _ _ h).mp he)
  · rintro rfl
    exact ⟨rfl,(FCRawSwitch.eq_ok _ _ _ rfl).mpr rfl⟩

theorem clippedExact (i : Key D) (x y : State D i) :
    acc (source D).step ((name D i x).zip (name D i y)) ↔
      FCWidth.clipped D.m x.val = some y.val := by
  have hpair : ((name D i x).zip (name D i y)).map (fun p => (some p.1.2,some p.2.2)) =
      RawOverlap.logicalConv (Tape.encode x.val) (Tape.encode y.val) := by
    rw [logicalConv_eq,←unpad _ _ (by rw [Tape.len,Tape.len,x.property,y.property])]
    conv => rhs; arg 2; rw [←snd D i x, ←snd D i y, List.zip_map]
    rw [List.map_map]
    rfl
  simp only [source,preMap_ok,hpair,source_step_on_config]
  unfold FCWidth.clipped
  cases h : Tape.next D.m x.val with
  | none => simp
  | some c =>
    simp only [Option.some_bind,Option.some.injEq]
    constructor
    · intro hc
      subst c
      simp [x.property,y.property]
    · intro hh
      split at hh
      · exact Option.some.inj hh
      · contradiction

variable (I : Init D)
def machine (i : Key D) : FCSwitch.Machine where
  V := State D i
  S := fun x y => FCWidth.clipped D.m x.val = some y.val
  det := fun h h' => Subtype.ext (Option.some.inj (h.symm.trans h'))
  Accept := fun x => D.m.act x.val.q x.val.head = none
  sink := by
    intro x y h hnone
    simp [FCWidth.clipped,Tape.next,hnone] at h
  start := I.state i
  init := I.live i

def lib : FCSwitch.Library := ⟨Key D,fun i => D.count i.val,machine D I⟩

def presentation : FCRawSwitch.Presentation (source D) (lib D I) where
  name := name D
  nonempty := by
    intro i x h
    have hl := snd D i x
    rw [h] at hl
    have hh := congrArg List.length hl
    simp [Tape.len,Tape.width] at hh
    omega
  uniq := by
    intro i x y h
    apply Subtype.ext
    apply encode_config_inj
    rw [←snd D i x,←snd D i y,h]
  config := configs D
  keys := keyExact D
  first := I.ok
  final := by
    intro i x
    exact (preMap_ok _ _ _).trans (by rw [snd D i x]; exact halt_exact D.m x.val)
  step := clippedExact D

#print axioms clippedExact
#print axioms presentation
end FCTapeAdapter
