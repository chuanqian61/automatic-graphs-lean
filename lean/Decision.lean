import Automata
import Finite

namespace Machines
variable {A : Type}

/-- Enumerate all words of lengths at most n. -/
def words (a : Table A) (n : Nat) : List (List A) :=
  (List.range (n+1)).flatMap (Checks.vectors a.values)

theorem words_complete (a : Table A) (n : Nat) (w : List A)
    (h : w.length ≤ n) : w ∈ words a n := by
  apply List.mem_flatMap.mpr
  refine ⟨w.length, List.mem_range.mpr (by omega), ?_⟩
  simpa using Checks.vec_mem (p := a.values) (l := w) id (fun x => a.all x)

/-- Deleting a return to the same prefix state preserves the final state. -/
theorem delete_loop (d : DFA A) (w : List A) (i j : Nat)
    (hij : i < j) (hj : j ≤ w.length)
    (he : (w.take i).foldl d.step d.init = (w.take j).foldl d.step d.init) :
    ((w.take i ++ w.drop j).foldl d.step d.init = w.foldl d.step d.init) ∧
      (w.take i ++ w.drop j).length < w.length := by
  constructor
  · rw [List.foldl_append, he, ← List.foldl_append, List.take_append_drop]
  · simp [List.length_take, List.length_drop, Nat.min_eq_left (Nat.le_trans (Nat.le_of_lt hij) hj)]
    omega

private theorem nodup_map_on {B C : Type} (f : B → C) (l : List B)
    (h : l.Nodup) (hinj : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp h
    apply List.nodup_cons.mpr
    refine ⟨?_,ih hl (fun j hj k hk he => hinj j (by simp [hj]) k (by simp [hk]) he)⟩
    intro hm
    obtain ⟨j,hj,he⟩ := List.mem_map.mp hm
    have eq := hinj j (by simp [hj]) i (by simp) he
    exact hi (eq ▸ hj)

/-- A nonempty language has an accepted word shorter than the state listing. -/
theorem short_word (d : DFA A) (w : List A) (hw : acc d w) :
    ∃ v, acc d v ∧ v.length < d.tab.values.length := by
  let _ := d.tab.eq
  suffices h : ∀ n, ∀ u : List A, u.length = n → acc d u →
      ∃ v, acc d v ∧ v.length < d.tab.values.length from h _ w rfl hw
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u hu ha
    let f : Nat → d.S := fun i => (u.take i).foldl d.step d.init
    by_cases hn : n < d.tab.values.length
    · exact ⟨u, ha, by omega⟩
    · have hle : d.tab.values.length ≤ n := by omega
      have hrepeat : ∃ i j, i < j ∧ j ≤ d.tab.values.length ∧ f i = f j := by
        apply Classical.byContradiction
        intro hnone
        have hd : ((List.range (d.tab.values.length + 1)).map f).Nodup := by
          apply nodup_map_on f _ List.nodup_range
          intro i hi j hj he
          have hi' := List.mem_range.mp hi
          have hj' := List.mem_range.mp hj
          by_cases hij : i < j
          · exact False.elim (hnone ⟨i,j,hij,by omega,he⟩)
          · by_cases hji : j < i
            · exact False.elim (hnone ⟨j,i,hji,by omega,he.symm⟩)
            · omega
        have hc := Checks.pigeonBound (p := d.tab.values) hd (fun z _ => d.tab.all z)
        simp only [List.length_map,List.length_range] at hc
        omega
      obtain ⟨i,j,hij,hj,he⟩ := hrepeat
      have hd := delete_loop d u i j hij (by omega) he
      have hacc : acc d (u.take i ++ u.drop j) := by simpa [acc, hd.1] using ha
      exact ih _ (by omega) _ rfl hacc

def nonempty (a : Table A) (d : DFA A) : Bool :=
  (words a d.tab.values.length).any (fun w => d.out (w.foldl d.step d.init))

theorem nonempty_correct (a : Table A) (d : DFA A) :
    nonempty a d = true ↔ ∃ w, acc d w := by
  unfold nonempty
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,_,h⟩
    exact ⟨w,h⟩
  · rintro ⟨w,hw⟩
    obtain ⟨v,hv,hl⟩ := short_word d w hw
    exact ⟨v,words_complete a _ _ (by omega),hv⟩

#print axioms nonempty_correct
end Machines

namespace Machines
variable {A B : Type}

def boolTable : Table Bool :=
  ⟨[true,false], by intro b; cases b <;> simp, inferInstance⟩

def optionTable (a : Table A) : Table (Option A) :=
  let _ := a.eq
  ⟨none :: a.values.map some, by
    intro x
    cases x with
    | none => simp
    | some x => exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,a.all _,rfl⟩),
    inferInstance⟩

@[simp] theorem finRange_mem {n : Nat} (i : Fin n) : i ∈ List.finRange n := by
  apply List.mem_iff_getElem.mpr
  exact ⟨i.val, by simp [i.isLt], by simp [List.getElem_finRange]⟩

def checkAll (n : Nat) (f : Fin n → Bool) : Bool :=
  (List.finRange n).all f

theorem checkAll_correct (n : Nat) (f : Fin n → Bool) :
    checkAll n f = true ↔ ∀ i, f i = true := by simp [checkAll, List.all_eq_true]

def trackTable (a : Table A) : (n : Nat) → Table (Fin n → A)
  | 0 => ⟨[Fin.elim0], by
     intro f
     have h : f = Fin.elim0 := funext (fun i => Fin.elim0 i)
     simp [h],
     fun f g => isTrue (funext (fun i => Fin.elim0 i))⟩
  | n+1 => by
    let _ := a.eq
    let t := trackTable a n
    refine ⟨a.values.flatMap (fun x => t.values.map (fun f => Fin.cases x f)), ?_, ?_⟩
    · intro f
      refine List.mem_flatMap.mpr ⟨f 0,a.all _,List.mem_map.mpr ⟨_,t.all (fun i => f i.succ),?_⟩⟩
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · rfl
    · intro f g
      exact decidable_of_iff (checkAll (n+1) (fun i => decide (f i = g i)) = true)
        ⟨fun h => funext (fun i => of_decide_eq_true ((checkAll_correct _ _).mp h i)),
          fun h => (checkAll_correct _ _).mpr (by subst g; simp)⟩

/-- Erasing letter map inverse image, executable without translating a whole word up front. -/
def skip (f : A → Option B) (d : DFA B) : DFA A :=
  ⟨d.S,d.tab,d.init,(fun s a => match f a with | none => s | some b => d.step s b),d.out⟩

theorem skip_ok (f : A → Option B) (d : DFA B) (w : List A) :
    acc (skip f d) w ↔ acc d (w.filterMap f) := by
  have h : ∀ s : d.S, w.foldl (skip f d).step s = (w.filterMap f).foldl d.step s := by
    induction w with
    | nil => intro s; rfl
    | cons a w ih =>
      intro s
      simp only [List.foldl_cons,ih, List.filterMap_cons]
      cases hf : f a <;> simp [skip,hf]
  change d.out (w.foldl (skip f d).step d.init) = true ↔ _
  rw [h]
  rfl

def universal (A : Type) : DFA A :=
  ⟨Unit,⟨[()],by intro x; cases x; simp,inferInstance⟩,(),fun _ _ => (),fun _ => true⟩

def conjAll (l : List (DFA A)) : DFA A := l.foldr conj (universal A)

theorem conjAll_ok (l : List (DFA A)) (w : List A) :
    acc (conjAll l) w ↔ ∀ d ∈ l, acc d w := by
  induction l with
  | nil => simp [conjAll,universal,acc]
  | cons d l ih =>
    change acc (conj d (conjAll l)) w ↔ _
    rw [both,ih]
    simp [List.forall_mem_cons]

def complement (d : DFA A) : DFA A :=
  {d with out := fun s => !d.out s}

theorem complement_ok (d : DFA A) (w : List A) :
    acc (complement d) w ↔ ¬ acc d w := by simp [acc,complement]

/-- Containment of two presented regular languages is decidable. -/
def includes (a : Table A) (p q : DFA A) : Bool :=
  !(nonempty a (conj p (complement q)))

theorem includes_correct (a : Table A) (p q : DFA A) :
    includes a p q = true ↔ ∀ w, acc p w → acc q w := by
  simp only [includes, Bool.not_eq_true', ← Bool.not_eq_true,
    nonempty_correct, not_exists, both, complement_ok]
  constructor
  · intro h w hw
    apply Classical.byContradiction
    intro hn
    exact h w ⟨hw,hn⟩
  · intro h w hn
    exact hn.2 (h w hn.1)

end Machines

namespace Machines
variable {A : Type}

private def unique {X : Type} [DecidableEq X] : List X → List X
  | [] => []
  | x::xs => let ys := unique xs; if x ∈ ys then ys else x::ys

@[simp] private theorem mem_unique {X : Type} [DecidableEq X] (x : X) (l : List X) :
    x ∈ unique l ↔ x ∈ l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    simp only [unique]
    by_cases h : a ∈ unique l
    · simp only [h,if_pos,ih,List.mem_cons]
      have ha := (ih a).mp h
      exact ⟨Or.inr,fun hc => hc.elim (fun eq => eq.symm ▸ ha) id⟩
    · simp [h,ih]

/-- Reachable states after at most n letters. Deduplicating the successor
    list avoids searching the complete state table in each round. -/
def frontier (a : Table A) (d : DFA A) : Nat → List d.S
  | 0 => [d.init]
  | n+1 =>
    let _ := d.tab.eq
    let prev := frontier a d n
    unique (prev ++ prev.flatMap (fun s => a.values.map (d.step s)))

theorem frontier_correct (a : Table A) (d : DFA A) (n : Nat) (s : d.S) :
    s ∈ frontier a d n ↔ ∃ w : List A, w.length ≤ n ∧ w.foldl d.step d.init = s := by
  let _ := d.tab.eq
  induction n generalizing s with
  | zero =>
    constructor
    · intro h
      have he : s = d.init := List.mem_singleton.mp h
      exact ⟨[],by simp,he.symm⟩
    · rintro ⟨w,hw,ha⟩
      have he : w = [] := List.length_eq_zero_iff.mp (by omega)
      subst w
      simp_all [frontier]
  | succ n ih =>
    simp only [frontier,mem_unique,List.mem_append,List.mem_flatMap,List.mem_map]
    constructor
    · rintro (ht|⟨t,ht,x,_,he⟩)
      · obtain ⟨w,hl,hs⟩ := (ih s).mp ht
        exact ⟨w,by omega,hs⟩
      · obtain ⟨w,hl,hs⟩ := (ih t).mp ht
        exact ⟨w++[x],by simp; omega,by simp [List.foldl_append,hs,he]⟩
    · rintro ⟨w,hl,hs⟩
      by_cases hw : w.length ≤ n
      · exact Or.inl ((ih _).mpr ⟨w,hw,hs⟩)
      · have hn : w ≠ [] := by intro h; subst w; simp at hw
        have hd : w.dropLast.length ≤ n := by rw [List.length_dropLast]; omega
        let t := w.dropLast.foldl d.step d.init
        let x := w.getLast hn
        have htx : d.step t x = s := by
          have hh : w.dropLast ++ [x] = w := List.dropLast_concat_getLast hn
          calc
            d.step t x = (w.dropLast ++ [x]).foldl d.step d.init := by simp [t,List.foldl_append]
            _ = s := hh.symm ▸ hs
        exact Or.inr ⟨t,(ih _).mpr ⟨w.dropLast,hd,rfl⟩,x,a.all x,htx⟩

def nonemptyFast (a : Table A) (d : DFA A) : Bool :=
  (frontier a d d.tab.values.length).any d.out

theorem nonemptyFast_correct (a : Table A) (d : DFA A) :
    nonemptyFast a d = true ↔ ∃ w, acc d w := by
  simp only [nonemptyFast,List.any_eq_true,frontier_correct]
  constructor
  · rintro ⟨s,⟨w,_,rfl⟩,ha⟩
    exact ⟨w,ha⟩
  · rintro ⟨w,hw⟩
    obtain ⟨v,hv,hl⟩ := short_word d w hw
    exact ⟨_,⟨v,by omega,rfl⟩,hv⟩

def includesFast (a : Table A) (p q : DFA A) : Bool :=
  !(nonemptyFast a (conj p (complement q)))

theorem includesFast_correct (a : Table A) (p q : DFA A) :
    includesFast a p q = true ↔ ∀ w, acc p w → acc q w := by
  have h : nonemptyFast a (conj p (complement q)) = nonempty a (conj p (complement q)) :=
    Bool.eq_iff_iff.mpr ((nonemptyFast_correct _ _).trans (nonempty_correct _ _).symm)
  simpa [includesFast,includes,h] using includes_correct a p q

#print axioms nonemptyFast_correct
end Machines
