import DFAImage
import TapePatterns
import NoPadding
import RawPair

/-!
A finite-description compiler for a *single* clock-free FC switch. cfg, init and
accept are DFA inputs over ordinary raw configuration words. key and step are
DFA inputs over equal-width words (agreement of immutable parameters; one step).
No hypothesis about their semantics is needed for the compiler theorem itself.
The midpoint bit repeats in every column. Padding, empty words and nonconstant
bits are rejected. key is imposed on all steps, acceptance links and midpoint links.
-/
namespace FCRawSwitch
open Machines RawScanners RawAssembly BC73Raw TapePatterns
variable {A : Type}

structure Source (A : Type) where
  tab : Table A
  cfg : DFA A
  init : DFA A
  accept : DFA A
  key : DFA (A × A)
  step : DFA (A × A)

abbrev Letter (A : Type) := Bool × A
abbrev Word (A : Type) := List (Letter A)
def payload (x : Word A) : List A := x.map Prod.snd

variable (D : Source A)

def Same (x y : List A) := x.length = y.length ∧ acc D.key (x.zip y)
def HasSucc (x : List A) := ∃ y, Same D x y ∧ acc D.cfg y ∧ acc D.step (x.zip y)
def Valid (b : Bool) (x : Word A) :=
  x ≠ [] ∧ (∀ p ∈ x, p.1 = b) ∧ acc D.cfg (payload x) ∧ (b = true → HasSucc D (payload x))
def Arc (x y : Word A) :=
  (Valid D false x ∧ Valid D false y ∧ acc D.init (payload x) ∧ acc D.accept (payload y)) ∨
  (Valid D true x ∧ Valid D false y ∧
    (payload x = payload y ∨ acc D.step ((payload x).zip (payload y))))
def Edge (x y : Word A) := Same D (payload x) (payload y) ∧ (Arc D x y ∨ Arc D y x)

def nonempty (A : Type) : DFA A :=
  ⟨_, Machines.boolTable, false,fun _ _ => true,id⟩

theorem nonempty_ok (w : List A) : acc (nonempty A) w ↔ w ≠ [] := by
  have h : ∀ l : List A, l.foldl (fun _ _ => true) true = true := by
    intro l
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases w with
  | nil => simp [acc,nonempty]
  | cons a l => simpa [acc,nonempty] using h l

def outgoing : DFA A :=
  proj D.tab D.cfg (preMap (conj D.key D.step) Prod.swap)

theorem outgoing_ok (x : List A) : acc (outgoing D) x ↔ HasSucc D x := by
  simp only [outgoing,project,preMap_ok,map_zip_swap,both,HasSucc,Same]
  constructor
  · rintro ⟨y,h,hy,hk,hs⟩
    exact ⟨y,⟨h.symm,hk⟩,hy,hs⟩
  · rintro ⟨y,⟨h,hk⟩,hy,hs⟩
    exact ⟨y,h.symm,hy,hk,hs⟩

def guard (b : Bool) : DFA (Letter A) :=
  conj (nonempty _) (conj (allBy (fun p => decide (p.1 = b)))
    (preMap (if b then conj D.cfg (outgoing D) else D.cfg) Prod.snd))

theorem guard_ok (b : Bool) (x : Word A) : acc (guard D b) x ↔ Valid D b x := by
  cases b <;> simp [guard,both,nonempty_ok,allBy_correct,preMap_ok,outgoing_ok,Valid,payload]

def eqDFA (a : Table A) : DFA (A × A) := by
  letI := a.eq
  exact allBy (fun p => decide (p.1 = p.2))

theorem eq_ok (a : Table A) (x y : List A) (h : x.length = y.length) :
    acc (eqDFA a) (x.zip y) ↔ x = y := by
  letI := a.eq
  simp only [eqDFA,allBy_correct,decide_eq_true_eq]
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      simp only [List.zip_cons_cons,List.forall_mem_cons, List.cons.injEq,ih y h]

def bothPayload (d : DFA (A × A)) : DFA (Letter A × Letter A) :=
  preMap d (fun p => (p.1.2,p.2.2))

theorem bothPayload_ok (d : DFA (A × A)) (x y : Word A) :
    acc (bothPayload d) (x.zip y) ↔ acc d ((payload x).zip (payload y)) := by
  rw [bothPayload,preMap_ok]
  exact iff_of_eq (congrArg (acc d) (BC73Raw.map_zip_pair Prod.snd Prod.snd x y))

def directed : DFA (Letter A × Letter A) :=
  either (conj (leftDFA (guard D false)) (conj (rightDFA (guard D false))
    (conj (leftDFA (preMap D.init Prod.snd)) (rightDFA (preMap D.accept Prod.snd)))))
    (conj (leftDFA (guard D true)) (conj (rightDFA (guard D false))
      (bothPayload (either (eqDFA D.tab) D.step))))

theorem directed_ok (x y : Word A) (h : x.length = y.length) :
    acc (directed D) (x.zip y) ↔ Arc D x y := by
  have hl : (payload x).length = (payload y).length := by simp [payload,h]
  simp only [directed,either_ok,both,BC73Raw.left_ok,BC73Raw.right_ok,
    List.map_fst_zip (Nat.le_of_eq h),List.map_snd_zip (Nat.le_of_eq h.symm),guard_ok,preMap_ok,bothPayload_ok,eq_ok _ _ _ hl,Arc]
  rfl

def vertexDFA := RawAssembly.either (guard D false) (guard D true)
def edgeDFA := NoPadding.rejectPads (conj (bothPayload D.key)
  (either (directed D) (preMap (directed D) Prod.swap)))
def alphabet := Machines.prod Machines.boolTable D.tab
def cols := Machines.prod (Machines.optionTable (alphabet D)) (Machines.optionTable (alphabet D))
def compiled : DFAImage × DFAImage :=
  (serializeDFA (alphabet D) (vertexDFA D),serializeDFA (cols D) (edgeDFA D))

theorem vertexExact (x : Word A) :
    acc (deserializeDFA (alphabet D) (compiled D).1) x ↔ Valid D false x ∨ Valid D true x := by
  simp only [compiled,serialize_recognizes,vertexDFA,either_ok,guard_ok]

theorem edgeExact (x y : Word A) :
    acc (deserializeDFA (cols D) (compiled D).2) (zipPad x y) ↔ Edge D x y := by
  simp only [compiled,serialize_recognizes,edgeDFA,NoPadding.padded_accept,both,
    bothPayload_ok,either_ok,preMap_ok,RawAssembly.map_zip_swap]
  by_cases h : x.length = y.length
  · rw [directed_ok D x y h,directed_ok D y x h.symm]
    simp [Edge,Same,payload,h]
  · simp [Edge,Same,payload,h]

#print axioms vertexExact
#print axioms edgeExact
end FCRawSwitch
