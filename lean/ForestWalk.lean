import CliqueDecision

/- Nonbacktracking walk automaton and a sharp finite word-witness bound.
   No forest assumption is needed to recognize the walks. The tree-geodesic
   argument is separate. Input edge DFA includes domain tests. -/
namespace ForestWalk
open Machines
variable {A : Type}

abbrev Column (A : Type) (k : Nat) := Fin (k+1) → A

def ix (k i : Nat) : Fin (k+1) :=
  if h : i ≤ k then ⟨i,Nat.lt_succ_of_le h⟩ else ⟨0,Nat.zero_lt_succ _⟩

def readRow {k : Nat} (w : List (Column A k)) (i : Nat) :=
  w.map (fun col => col (ix k i))

def select {k : Nat} (i j : Nat) (col : Column A k) :=
  some (some (col (ix k i)), some (col (ix k j)))

theorem select_ok {k : Nat} (i j : Nat) (w : List (Column A k)) :
    w.filterMap (select i j) = zipPad (readRow w i) (readRow w j) := by
  induction w with
  | nil => simp [readRow,zipPad]
  | cons x xs ih => simpa [select,readRow,zipPad] using ih

def batch (k m step : Nat) (e : DFA (Option A × Option A)) : DFA (Column A k) :=
  conjAll ((List.range m).map fun i => skip (select i (i+step)) e)

theorem batch_ok (k m step : Nat) (e : DFA (Option A × Option A))
    (w : List (Column A k)) :
    acc (batch k m step e) w ↔
    ∀ i, i < m → acc e (zipPad (readRow w i) (readRow w (i+step))) := by
  rw [batch,conjAll_ok]
  constructor
  · intro h i hi
    have hh := h _ (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    rw [skip_ok,select_ok] at hh
    exact hh
  · intro h d hd
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hd
    rw [skip_ok,select_ok]
    exact h i (List.mem_range.mp hi)

theorem prod_count {B C : Type} (x : Table B) (y : Table C) :
    (prod x y).values.length = x.values.length * y.values.length := by
  change (x.values.flatMap fun t => y.values.map (fun z => (t,z))).length = _
  generalize x.values = l
  induction l with
  | nil => simp
  | cons b l ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem conj_count {B : Type} (x y : DFA B) :
    (conj x y).tab.values.length = x.tab.values.length * y.tab.values.length :=
  prod_count x.tab y.tab

theorem batch_count (k m step : Nat) (e : DFA (Option A × Option A)) :
    (batch k m step e).tab.values.length = e.tab.values.length ^ m := by
  suffices h : ∀ l : List Nat,
      (conjAll (A:=Column A k) (l.map fun i => skip (select i (i+step)) e)).tab.values.length =
      e.tab.values.length ^ l.length by simpa [batch] using h (List.range m)
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.length_cons,Nat.pow_succ, Nat.mul_comm]
    change (conj _ (conjAll _)).tab.values.length = _
    rw [conj_count,ih]
    rfl

def scanner (a : Table A) (e : DFA (Option A × Option A)) (k : Nat) : DFA (Column A k) :=
  conj (batch k k 1 e) (batch k (k-1) 2 (diffDFA a))

theorem scanner_count (a : Table A) (e : DFA (Option A × Option A)) (k : Nat) :
    (scanner a e k).tab.values.length = e.tab.values.length ^ k * 2^(k-1) := by
  rw [scanner,conj_count,batch_count,batch_count]
  rfl

def Walk (e : DFA (Option A × Option A)) (k n : Nat) :=
  ∃ p : Nat → List A, (∀ i, i ≤ k → (p i).length = n) ∧
    (∀ i, i < k → acc e (zipPad (p i) (p (i+1)))) ∧
    (∀ i, i < k-1 → p i ≠ p (i+2))

theorem scanner_spec (a : Table A) (e : DFA (Option A × Option A)) (k n : Nat) :
    (∃ w, w.length = n ∧ acc (scanner a e k) w) ↔ Walk e k n := by
  constructor
  · rintro ⟨w,rfl,hw⟩
    rw [scanner,both,batch_ok,batch_ok] at hw
    exact ⟨readRow w,by simp [readRow],hw.1,fun i hi => (diffDFA_zip ..).mp (hw.2 i hi)⟩
  · rintro ⟨p,hp,he,hb⟩
    let w : List (Column A k) := List.ofFn (fun t : Fin n => fun i : Fin (k+1) =>
      (p i.val)[t.val]'(by rw [hp _ (by omega)]; exact t.isLt))
    have r : ∀ i, i ≤ k → readRow w i = p i := by
      intro i hi
      apply List.ext_getElem
      · simp [readRow,w,hp i hi]
      · intro j h1 h2
        simp only [readRow,List.getElem_map,w,List.getElem_ofFn,ix,dif_pos hi]
    refine ⟨w,by simp [w],?_⟩
    rw [scanner,both,batch_ok,batch_ok]
    constructor
    · intro i hi
      rw [r i (by omega),r (i+1) (by omega)]
      exact he i hi
    · intro i hi
      rw [diffDFA_zip,r i (by omega),r (i+2) (by omega)]
      exact hb i hi

def existsWalk (a : Table A) (e : DFA (Option A × Option A)) (k : Nat) :=
  nonemptyFast (trackTable a (k+1)) (scanner a e k)

theorem existsWalk_spec (a : Table A) (e : DFA (Option A × Option A)) (k : Nat) :
    existsWalk a e k = true ↔ ∃ n, Walk e k n := by
  rw [existsWalk,nonemptyFast_correct]
  constructor
  · rintro ⟨w,h⟩
    exact ⟨w.length,(scanner_spec a e k w.length).mp ⟨w,rfl,h⟩⟩
  · rintro ⟨n,hw⟩
    obtain ⟨w,_,h⟩ := (scanner_spec a e k n).mpr hw
    exact ⟨w,h⟩

theorem short_walk (a : Table A) (e : DFA (Option A × Option A)) (k n : Nat)
    (hk : k ≥ 1) (hl : ¬ acc e (zipPad [] [])) (hw : Walk e k n) :
    ∃ m, 1 ≤ m ∧ m < e.tab.values.length ^ k * 2^(k-1) ∧ Walk e k m := by
  obtain ⟨w,_,h⟩ := (scanner_spec a e k n).mpr hw
  obtain ⟨u,hu,hb⟩ := short_word _ _ h
  rw [scanner_count] at hb
  have hw' := (scanner_spec a e k u.length).mp ⟨u,rfl,hu⟩
  refine ⟨u.length,?_,hb,hw'⟩
  by_cases hz : u.length = 0
  · obtain ⟨p,hp,he,_⟩ := hw'
    have h0 := List.length_eq_zero_iff.mp ((hp 0 (by omega)).trans hz)
    have h1 := List.length_eq_zero_iff.mp ((hp 1 (by omega)).trans hz)
    have h' := he 0 (by omega)
    rw [h0,h1] at h'
    exact False.elim (hl h')
  · omega

#print axioms existsWalk_spec
#print axioms short_walk
end ForestWalk
