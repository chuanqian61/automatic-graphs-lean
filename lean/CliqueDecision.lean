import Decision

namespace Machines
variable {A : Type}

/-- A synchronous column of k tracks, with right padding represented by none. -/
abbrev Col (A : Type) (k : Nat) := Fin k → Option A

def colGuard {k : Nat} (seen : Fin k → Bool) (c : Col A k) : Bool :=
  (List.finRange k).any (fun i => (c i).isSome) &&
    checkAll k (fun i => !seen i || (c i).isNone)

def legalFrom {k : Nat} (seen : Fin k → Bool) : List (Col A k) → Prop
  | [] => True
  | c::cs =>
    (∃ i, (c i).isSome = true) ∧
    (∀ i, seen i = true → c i = none) ∧
    legalFrom (fun i => (c i).isNone) cs

def legalDFA (A : Type) (k : Nat) : DFA (Col A k) :=
  ⟨Bool × (Fin k → Bool), prod boolTable (trackTable boolTable k),
    (true,fun _ => false), (fun s c => (s.1 && colGuard s.2 c, fun i => (c i).isNone)), Prod.fst⟩

theorem legalFrom_correct {k : Nat} (seen : Fin k → Bool) (ok : Bool)
    (cs : List (Col A k)) :
    ((cs.foldl (legalDFA A k).step (ok,seen)).1 = true) ↔
      ok = true ∧ legalFrom seen cs := by
  induction cs generalizing ok seen with
  | nil => simp [legalFrom]
  | cons c cs ih =>
    simp only [List.foldl_cons]
    change ((cs.foldl (legalDFA A k).step (ok && colGuard seen c,fun i => (c i).isNone)).1 = true) ↔ _
    rw [ih]
    simp only [legalFrom, colGuard, Bool.and_eq_true, List.any_eq_true,
      finRange_mem, true_and, checkAll_correct]
    have hd (i : Fin k) :
        (!seen i || (c i).isNone) = true ↔ (seen i = true → c i = none) := by
      cases hs : seen i <;> cases hc : c i <;> simp [hs,hc]
    simp only [hd]
    constructor
    · rintro ⟨⟨ho,hc,hp⟩,hr⟩
      exact ⟨ho,hc,hp,hr⟩
    · rintro ⟨ho,hc,hp,hr⟩
      exact ⟨⟨ho,hc,hp⟩,hr⟩

theorem legalDFA_correct {k : Nat} (cs : List (Col A k)) :
    acc (legalDFA A k) cs ↔ legalFrom (fun _ => false) cs := by
  change ((cs.foldl (legalDFA A k).step (true,fun _ => false)).1 = true) ↔ _
  rw [legalFrom_correct]
  simp

def pairCol {k : Nat} (i j : Fin k) (c : Col A k) : Option (Option A × Option A) :=
  match c i,c j with
  | none,none => none
  | x,y => some (x,y)

abbrev row {k : Nat} (cs : List (Col A k)) (i : Fin k) : List A :=
  cs.filterMap (fun c => c i)

abbrev pairView {k : Nat} (cs : List (Col A k)) (i j : Fin k) :
    List (Option A × Option A) :=
  cs.filterMap (pairCol i j)

/-- The two-word convolution that removes the simultaneous padding suffix. -/
def zipPad (u v : List A) : List (Option A × Option A) :=
  match u,v with
  | [], [] => []
  | a::as, [] => (some a,none) :: zipPad as []
  | [], b::bs => (none,some b) :: zipPad [] bs
  | a::as, b::bs => (some a,some b) :: zipPad as bs
termination_by u.length + v.length

private theorem slept_none {k : Nat} (cs : List (Col A k))
    (seen : Fin k → Bool) (h : legalFrom seen cs) (i : Fin k) (hi : seen i = true) :
    row cs i = [] := by
  induction cs generalizing seen with
  | nil => rfl
  | cons c cs ih =>
    have e : c i = none := h.2.1 _ hi
    have ht := ih (fun j => (c j).isNone) h.2.2 (by simp [e])
    simp [List.filterMap_cons,e,ht]

theorem projection_correct {k : Nat} (cs : List (Col A k))
    (seen : Fin k → Bool) (h : legalFrom seen cs) (i j : Fin k) :
    pairView cs i j = zipPad (row cs i) (row cs j) := by
  induction cs generalizing seen with
  | nil => simp [zipPad]
  | cons c cs ih =>
    have ht := ih (fun j => (c j).isNone) h.2.2
    cases hi : c i <;> cases hj : c j
    · have e1 := slept_none cs _ h.2.2 i (by simp [hi])
      have e2 := slept_none cs _ h.2.2 j (by simp [hj])
      simp [List.filterMap_cons,pairCol,hi,hj,ht,e1,e2,zipPad]
    · have e1 := slept_none cs _ h.2.2 i (by simp [hi])
      simp [List.filterMap_cons,pairCol,hi,hj,ht,e1,zipPad]
    · have e2 := slept_none cs _ h.2.2 j (by simp [hj])
      simp [List.filterMap_cons,pairCol,hi,hj,ht,e2,zipPad]
    · simp [List.filterMap_cons,pairCol,hi,hj,ht,zipPad]

def diffDFA (a : Table A) : DFA (Option A × Option A) :=
  let _ := a.eq
  ⟨Bool,boolTable,false,fun b (x,y) => b || decide (x ≠ y),id⟩

theorem diffDFA_zip (a : Table A) (u v : List A) :
    acc (diffDFA a) (zipPad u v) ↔ u ≠ v := by
  let _ := a.eq
  have always (w : List (Option A × Option A)) :
      w.foldl (diffDFA a).step true = true := by
    induction w with
    | nil => rfl
    | cons c cs ih => simpa [diffDFA] using ih
  suffices h : ∀ n, ∀ u v : List A, u.length + v.length = n →
      ((zipPad u v).foldl (diffDFA a).step false = true ↔ u ≠ v) from h _ u v rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v hn
    cases u with
    | nil =>
      cases v with
      | nil => simp [zipPad]
      | cons b bs =>
        rw [zipPad,List.foldl_cons]
        have he : (diffDFA a).step false (none,some b) = true := by simp [diffDFA]
        rw [he,always]
        simp
    | cons b bs =>
      cases v with
      | nil =>
        rw [zipPad,List.foldl_cons]
        have he : (diffDFA a).step false (some b,none) = true := by simp [diffDFA]
        rw [he,always]
        simp
      | cons c cs =>
        by_cases hbc : b=c
        · subst c
          have ht := ih (bs.length+cs.length) (by simp at hn; omega) bs cs rfl
          rw [zipPad,List.foldl_cons]
          change (zipPad bs cs).foldl (diffDFA a).step (false || decide ((some b : Option A) ≠ some b)) = true ↔ _
          simpa using ht
        · rw [zipPad,List.foldl_cons]
          have hs : (diffDFA a).step false (some b,some c) = true := by simp [diffDFA,hbc]
          rw [hs,always]
          simp [hbc]

/-- Select actual coordinates and edges; both tests consume their own legal word convolution. -/
def cliqueDFA (a : Table A) (v : DFA A) (e : DFA (Option A × Option A))
    (k : Nat) : DFA (Col A k) :=
  conj (legalDFA A k)
    (conj (conjAll ((List.finRange k).map fun i => skip (fun c => c i) v))
      (conjAll ((List.finRange k).flatMap fun i =>
        ((List.finRange k).filter fun j => decide (i < j)).map fun j =>
          skip (pairCol i j) (conj e (diffDFA a)))))

def tupleClique {k : Nat} (v : DFA A) (e : DFA (Option A × Option A))
    (ws : Fin k → List A) : Prop :=
  (∀ i, acc v (ws i)) ∧
  (∀ i j, i < j → ws i ≠ ws j ∧ acc e (zipPad (ws i) (ws j)))

theorem cliqueDFA_correct (a : Table A) (v : DFA A) (e : DFA (Option A × Option A))
    (k : Nat) (cs : List (Col A k)) :
    acc (cliqueDFA a v e k) cs ↔
      legalFrom (fun _ => false) cs ∧ tupleClique v e (row cs) := by
  simp only [cliqueDFA,both,legalDFA_correct,conjAll_ok]
  constructor
  · rintro ⟨hl,hv,he⟩
    refine ⟨hl,?_,?_⟩
    · intro i
      exact (skip_ok _ _ _).mp (hv _ (List.mem_map.mpr ⟨i,finRange_mem i,rfl⟩))
    · intro i j hj
      have hm : skip (pairCol i j) (conj e (diffDFA a)) ∈
          (List.finRange k).flatMap (fun i =>
            ((List.finRange k).filter fun j => decide (i < j)).map fun j =>
              skip (pairCol i j) (conj e (diffDFA a))) :=
        List.mem_flatMap.mpr ⟨i,finRange_mem i,
          List.mem_map.mpr ⟨j, by simp [List.mem_filter,hj],rfl⟩⟩
      have hpair := (skip_ok _ _ _).mp (he _ hm)
      change acc (conj e (diffDFA a)) (pairView cs i j) at hpair
      rw [projection_correct cs _ hl,both,diffDFA_zip] at hpair
      exact ⟨hpair.2,hpair.1⟩
  · rintro ⟨hl,hv,he⟩
    refine ⟨hl,?_,?_⟩
    · intro d hd
      obtain ⟨i,_,rfl⟩ := List.mem_map.mp hd
      exact (skip_ok _ _ _).mpr (hv i)
    · intro d hd
      obtain ⟨i,_,hm⟩ := List.mem_flatMap.mp hd
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
      have h := he i j (of_decide_eq_true (List.mem_filter.mp hj).2)
      apply (skip_ok _ _ _).mpr
      change acc (conj e (diffDFA a)) (pairView cs i j)
      rw [projection_correct cs _ hl,both,diffDFA_zip]
      exact ⟨h.2,h.1⟩

def hasClique (a : Table A) (v : DFA A) (e : DFA (Option A × Option A)) (k : Nat) : Bool :=
  nonemptyFast (trackTable (optionTable a) k) (cliqueDFA a v e k)


private theorem mem_sum_le (x : Nat) (l : List Nat) (hm : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    rcases List.mem_cons.mp hm with h|h
    · simp [h]
    · have := ih h
      simp only [List.sum_cons]
      omega

/-- Every finite word tuple admits a legal convolution; empty words require no
    artificial row, and even the zero-track tuple is covered. -/
theorem realizeConvolution {k : Nat} (ws : Fin k → List A) :
    ∃ cs : List (Col A k), legalFrom (fun _ => false) cs ∧ row cs = ws := by
  suffices h : ∀ n, ∀ (ws : Fin k → List A) (seen : Fin k → Bool),
      (∀ i, (ws i).length ≤ n) →
      (∀ i, seen i = true → ws i = []) →
      ∃ cs : List (Col A k), legalFrom seen cs ∧ row cs = ws by
    let n := ((List.finRange k).map (fun i => (ws i).length)).sum
    have hb (i : Fin k) : (ws i).length ≤ n := by
      have hm : (ws i).length ∈ (List.finRange k).map (fun i => (ws i).length) :=
        List.mem_map.mpr ⟨i,finRange_mem i,rfl⟩
      exact mem_sum_le _ _ hm
    exact h n ws (fun _ => false) hb (by simp)
  intro n
  induction n with
  | zero =>
    intro ws seen hb _
    refine ⟨[],trivial,?_⟩
    funext i
    have he : (ws i).length = 0 := by have := hb i; omega
    exact (List.length_eq_zero_iff.mp he).symm
  | succ n ih =>
    intro ws seen hb hs
    by_cases hall : ∀ i, ws i = []
    · exact ⟨[],trivial,funext (fun i => (hall i).symm)⟩
    · let c : Col A k := fun i => (ws i).head?
      obtain ⟨cs,hlegal,hrow⟩ := ih (fun i => (ws i).tail) (fun i => (c i).isNone)
        (by
          intro i
          have hb' := hb i
          cases he : ws i <;> simp_all [List.length_tail] <;> omega)
        (by
          intro i hi
          cases he : ws i with
          | nil => simp [he]
          | cons a l => simp [c,he] at hi)
      refine ⟨c::cs,⟨?_,?_,hlegal⟩,?_⟩
      · apply Classical.byContradiction
        intro h
        apply hall
        intro i
        cases he : ws i with
        | nil => rfl
        | cons a l => exact False.elim (h ⟨i,by simp [c,he]⟩)
      · intro i hi
        simp [c,hs i hi]
      · funext i
        have e := congrFun hrow i
        change cs.filterMap (fun x => x i) = (ws i).tail at e
        change (c::cs).filterMap (fun x => x i) = ws i
        rw [List.filterMap_cons,e]
        cases he : ws i <;> simp [c,he]

/-- Decision theorem for all word lengths and arbitrary padded edge automata. -/
theorem hasClique_correct (a : Table A) (v : DFA A) (e : DFA (Option A × Option A)) (k : Nat) :
    hasClique a v e k = true ↔ ∃ ws : Fin k → List A, tupleClique v e ws := by
  simp only [hasClique,nonemptyFast_correct,cliqueDFA_correct]
  constructor
  · rintro ⟨cs,_,hc⟩
    exact ⟨row cs,hc⟩
  · rintro ⟨ws,h⟩
    obtain ⟨cs,hl,he⟩ := realizeConvolution ws
    exact ⟨cs,hl,he.symm ▸ h⟩

/-- A concrete existential decidable predicate for finite clique boundedness. -/
def bclWitness (a : Table A) (v : DFA A) (e : DFA (Option A × Option A)) (n : Nat) : Bool :=
  !(hasClique a v e (n+1))

theorem bclWitness_correct (a : Table A) (v : DFA A) (e : DFA (Option A × Option A)) :
    (∃ n, bclWitness a v e n = true) ↔
      ∃ n, ¬∃ ws : Fin (n+1) → List A, tupleClique v e ws := by
  simp only [bclWitness, Bool.not_eq_true', ← Bool.not_eq_true, hasClique_correct]

#print axioms cliqueDFA_correct
#print axioms hasClique_correct
#print axioms bclWitness_correct
end Machines
