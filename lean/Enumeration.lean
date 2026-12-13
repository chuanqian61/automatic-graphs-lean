import ColoringDecision

namespace Machines
variable {A B : Type}

def finTable (n : Nat) : Table (Fin n) :=
  ⟨List.finRange n,finRange_mem,inferInstance⟩

/-- Construct a table of all functions by finite point overrides. -/
def fnList [DecidableEq A] (b : Table B) (default : B) : List A → List (A → B)
  | [] => [fun _ => default]
  | a::as => (fnList b default as).flatMap (fun f =>
    b.values.map (fun v => fun x => if x=a then v else f x))

theorem fnList_covers [DecidableEq A] (b : Table B) (default : B) (l : List A)
    (f : A → B) : ∃ g ∈ fnList b default l, ∀ x ∈ l, g x = f x := by
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons a l ih =>
    obtain ⟨g,hg,he⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f a,b.all _,rfl⟩⟩,?_⟩
    intro x hx
    split
    · next eq => rw [eq]
    · next ne => exact he x ((List.mem_cons.mp hx).resolve_left ne)

def fnTable (a : Table A) (b : Table B) (default : B) : Table (A → B) := by
  let _ := a.eq
  let _ := b.eq
  refine ⟨fnList b default a.values,?_,?_⟩
  · intro f
    obtain ⟨g,hg,h⟩ := fnList_covers b default a.values f
    have e : g=f := funext (fun x => h x (a.all x))
    exact e ▸ hg
  · intro f g
    exact decidable_of_iff (a.values.all (fun x => decide (f x=g x)) = true)
      ⟨fun h => funext (fun x => of_decide_eq_true (List.all_eq_true.mp h x (a.all x))),
        fun h => by subst g; simp⟩

structure IndexedDFA (A : Type) (n : Nat) where
  init : Fin (n+1)
  step : Fin (n+1) → A → Fin (n+1)
  out : Fin (n+1) → Bool

def IndexedDFA.runDFA {n : Nat} (d : IndexedDFA A n) : DFA A :=
  ⟨_,finTable _,d.init,d.step,d.out⟩

def idxState (d : DFA A) (s : d.S) : Fin (d.tab.values.length+1) := by
  letI : DecidableEq d.S := d.tab.eq
  letI : BEq d.S := instBEqOfDecidableEq
  letI : LawfulBEq d.S := inferInstance
  exact ⟨d.tab.values.idxOf s,by
    have h := List.idxOf_lt_length (a:=s) (d.tab.all s)
    omega⟩

def valState (d : DFA A) (s : Fin (d.tab.values.length+1)) : d.S :=
  d.tab.values.getD s.val d.init

theorem state_recover (d : DFA A) (s : d.S) : valState d (idxState d s) = s := by
  letI : DecidableEq d.S := d.tab.eq
  letI : BEq d.S := instBEqOfDecidableEq
  letI : LawfulBEq d.S := inferInstance
  have h := List.idxOf_lt_length (a:=s) (d.tab.all s)
  change d.tab.values.getD (d.tab.values.idxOf s) d.init = s
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h]
  apply eq_of_beq
  exact List.findIdx_getElem (p := (· == s)) (xs := d.tab.values) (w := h)

def indexDFA (d : DFA A) : IndexedDFA A d.tab.values.length :=
  ⟨idxState d d.init,fun q a => idxState d (d.step (valState d q) a), fun q => d.out (valState d q)⟩

theorem indexDFA_correct (d : DFA A) (w : List A) :
    acc (indexDFA d).runDFA w ↔ acc d w := by
  have h : ∀ s : d.S, w.foldl (indexDFA d).step (idxState d s) =
      idxState d (w.foldl d.step s) := by
    induction w with
    | nil => intro s; rfl
    | cons a w ih => 
      intro s
      simp only [List.foldl_cons]
      have he : (indexDFA d).step (idxState d s) a = idxState d (d.step s a) := by
        simp [indexDFA,state_recover]
      rw [he,ih]
  change (d.out (valState d (w.foldl (indexDFA d).step (idxState d d.init))) = true) ↔ _
  rw [h,state_recover]
  rfl

def codesAt (a : Table A) (n : Nat) : List (IndexedDFA A n) :=
  let t := finTable (n+1)
  let d := fnTable t (fnTable a t 0) (fun _ => 0)
  let o := fnTable t boolTable true
  t.values.flatMap (fun q => d.values.flatMap (fun f => o.values.map (IndexedDFA.mk q f)))

theorem codesAt_complete (a : Table A) (n : Nat) (d : IndexedDFA A n) :
    d ∈ codesAt a n := by
  rcases d with ⟨q,f,o⟩
  apply List.mem_flatMap.mpr
  refine ⟨q,(finTable (n+1)).all q,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨f,(fnTable (finTable (n+1)) (fnTable a (finTable (n+1)) 0) (fun _ => 0)).all f,?_⟩
  exact List.mem_map.mpr ⟨o,(fnTable (finTable (n+1)) boolTable true).all o,rfl⟩

def allDFA (a : Table A) (n : Nat) : List (DFA A) :=
  (List.range (n+1)).flatMap (fun k => (codesAt a k).map IndexedDFA.runDFA)

theorem index_mem (a : Table A) (n : Nat) (d : DFA A) (h : d.tab.values.length ≤ n) :
    (indexDFA d).runDFA ∈ allDFA a n := by
  exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨_,codesAt_complete a _ (indexDFA d),rfl⟩⟩

def vectorsU {T : Type u} (p : List T) : Nat → List (List T)
  | 0 => [[]]
  | n+1 => p.flatMap (fun t => (vectorsU p n).map (t :: ·))

theorem vectorsU_mem {T : Type u} {C : Type v} {p : List T} {l : List C}
    (f : C → T) (h : ∀ i ∈ l, f i ∈ p) : l.map f ∈ vectorsU p l.length := by
  induction l with
  | nil => simp [vectorsU]
  | cons c cs ih =>
    exact List.mem_flatMap.mpr ⟨f c,h c (by simp),
      List.mem_map.mpr ⟨_,ih (fun i hi => h i (by simp [hi])),rfl⟩⟩

/-- Finite evaluation of the first n workspace-size bounds:
    both witness length and state counts are at most n+1. -/
def rcSearch (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (n : Nat) : Bool :=
  ((List.range (n+1)).flatMap (vectorsU (allDFA a n))).any (coverValid a v e)

def rsSearch (a : Table A) (r₁ r₂ : DFA (PadPair A)) (n : Nat) : Bool :=
  let ds := allDFA a n
  let ps := ds.flatMap (fun p => ds.map (fun q => (p,q)))
  ((List.range (n+1)).flatMap (vectorsU ps)).any (separatorValid a r₁ r₂)

private theorem boundList (l : List (DFA A)) :
    ∃ n, l.length ≤ n ∧ ∀ d ∈ l, d.tab.values.length ≤ n := by
  induction l with
  | nil => exact ⟨0,by simp⟩
  | cons a l ih =>
    obtain ⟨n,hl,hd⟩ := ih
    refine ⟨n+a.tab.values.length+1,by simp; omega,?_⟩
    intro d hm
    rcases List.mem_cons.mp hm with rfl|hm
    · omega
    · have := hd d hm
      omega

theorem rcSearch_correct (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :
    (∃ n, rcSearch a v e n = true) ↔ ∃ l : List (DFA A), colorCover v e l := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨l,_,hc⟩ := List.any_eq_true.mp hn
    exact ⟨l,(coverValid_correct _ _ _ _).mp hc⟩
  · rintro ⟨l,hl⟩
    obtain ⟨n,hlen,hs⟩ := boundList l
    let f : DFA A → DFA A := fun d => (indexDFA d).runDFA
    refine ⟨n,List.any_eq_true.mpr ⟨l.map f,?_ ,(coverValid_correct _ _ _ _).mpr ⟨?_,?_⟩⟩⟩
    · exact List.mem_flatMap.mpr ⟨l.length,List.mem_range.mpr (by omega),
        vectorsU_mem f (fun d hd => index_mem a n d (hs d hd))⟩
    · intro u hu
      obtain ⟨d,hd,ha⟩ := hl.1 u hu
      exact ⟨f d,List.mem_map.mpr ⟨d,hd,rfl⟩,(indexDFA_correct _ _).mpr ha⟩
    · intro d hd u w hu hw hc hd'
      obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hd
      exact hl.2 orig ho u w hu hw ((indexDFA_correct _ _).mp hc) ((indexDFA_correct _ _).mp hd')

theorem rsSearch_correct (a : Table A) (r₁ r₂ : DFA (PadPair A)) :
    (∃ n, rsSearch a r₁ r₂ n = true) ↔ ∃ l : List (DFA A × DFA A), recognizedSep r₁ r₂ l := by
  constructor
  · rintro ⟨n,hn⟩
    obtain ⟨l,_,hc⟩ := List.any_eq_true.mp hn
    exact ⟨l,(separatorValid_correct _ _ _ _).mp hc⟩
  · rintro ⟨l,hl⟩
    obtain ⟨n,hn,hs⟩ := boundList (l.map Prod.fst ++ l.map Prod.snd)
    have hn' : l.length ≤ n := by simp at hn; omega
    let f : DFA A × DFA A → DFA A × DFA A := fun (p,q) => ((indexDFA p).runDFA,(indexDFA q).runDFA)
    refine ⟨n,List.any_eq_true.mpr ⟨l.map f,?_,(separatorValid_correct _ _ _ _).mpr ⟨?_,?_⟩⟩⟩
    · apply List.mem_flatMap.mpr
      refine ⟨l.length,List.mem_range.mpr (by omega),vectorsU_mem f ?_⟩
      intro pq hm
      have hp := index_mem a n pq.1 (hs pq.1 (List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨pq,hm,rfl⟩))))
      have hq := index_mem a n pq.2 (hs pq.2 (List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨pq,hm,rfl⟩))))
      exact List.mem_flatMap.mpr ⟨_,hp,List.mem_map.mpr ⟨_,hq,rfl⟩⟩
    · intro u w h
      obtain ⟨pq,hp,hc,hd⟩ := hl.1 u w h
      exact ⟨f pq,List.mem_map.mpr ⟨pq,hp,rfl⟩,(indexDFA_correct _ _).mpr hc,(indexDFA_correct _ _).mpr hd⟩
    · intro u w hr
      rintro ⟨pq,hp,hc,hd⟩
      obtain ⟨orig,ho,rfl⟩ := List.mem_map.mp hp
      exact hl.2 u w hr ⟨orig,ho,(indexDFA_correct _ _).mp hc,(indexDFA_correct _ _).mp hd⟩

#print axioms rcSearch_correct
#print axioms rsSearch_correct
end Machines
