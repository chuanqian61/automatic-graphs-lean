import RawOverlap

namespace RawAssembly
open Machines RawHistory RawScanners RawOverlap History
variable {A : Type}

def either (p q : DFA A) : DFA A :=
 ⟨_,prod p.tab q.tab,(p.init,q.init),fun s a => (p.step s.1 a,q.step s.2 a),
   fun s => p.out s.1 || q.out s.2⟩

theorem either_ok (p q : DFA A) (w : List A) :
    acc (either p q) w ↔ acc p w ∨ acc q w := by
  have h : ∀ s : p.S × q.S, w.foldl (fun z a => (p.step z.1 a,q.step z.2 a)) s =
      (w.foldl p.step s.1,w.foldl q.step s.2) := by
    induction w with
    | nil => intro s; rfl
    | cons a w ih => intro s; exact ih _
  simp only [acc,either,h,Bool.or_eq_true]

def push (d : DFA A) (f : d.S → Bool) (a : A) (z : d.S) : Bool :=
  let _ := d.tab.eq
  d.tab.values.any (fun q => f q && decide (d.step q a = z))

theorem push_ok (d : DFA A) (f : d.S → Bool) (a : A) (z : d.S) :
    push d f a z = true ↔ ∃ q, f q = true ∧ d.step q a = z := by
  simp only [push,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨q,_,hq,hz⟩
    exact ⟨q,hq,hz⟩
  · rintro ⟨q,hq,hz⟩
    exact ⟨q,d.tab.all _,hq,hz⟩

def seed (d : DFA A) (f : d.S → Bool) (accept : Bool) (z : d.S) : Bool :=
  let _ := d.tab.eq
  f z || (accept && decide (z=d.init))

theorem seed_ok (d : DFA A) (f : d.S → Bool) (accept : Bool) (z : d.S) :
    seed d f accept z = true ↔ f z = true ∨ (accept = true ∧ z=d.init) := by
  simp only [seed,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq]

def hasAcc (d : DFA A) (f : d.S → Bool) : Bool :=
  d.tab.values.any (fun q => f q && d.out q)

theorem hasAcc_ok (d : DFA A) (f : d.S → Bool) :
    hasAcc d f = true ↔ ∃ q, f q = true ∧ d.out q = true := by
  simp only [hasAcc,List.any_eq_true,Bool.and_eq_true]
  constructor
  · rintro ⟨q,_,hq,hz⟩
    exact ⟨q,hq,hz⟩
  · rintro ⟨q,hq,hz⟩
    exact ⟨q,d.tab.all _,hq,hz⟩

def catInit (p q : DFA A) : p.S × (q.S → Bool) :=
  (p.init,seed q (fun _ => false) (p.out p.init))

def catStep (p q : DFA A) (st : p.S × (q.S → Bool)) (a : A) :
    p.S × (q.S → Bool) :=
  let p' := p.step st.1 a
  (p',seed q (push q st.2 a) (p.out p'))

def cat (p q : DFA A) : DFA A :=
  ⟨_,prod p.tab (powers q.tab),catInit p q,catStep p q,fun s => hasAcc q s.2⟩

theorem snocCases {w x y : List A} {a : A} (h : w++[a]=x++y) :
    (x=w++[a] ∧ y=[]) ∨ ∃ z, w=x++z ∧ y=z++[a] := by
  have e : y = [] ∨ ∃ z b, y=z++[b] := by
    clear h
    induction y with
    | nil => exact Or.inl rfl
    | cons b y ih =>
      rcases ih with h|⟨z,c,h⟩
      · subst y
        exact Or.inr ⟨[],b,rfl⟩
      · exact Or.inr ⟨b::z,c,by simp [h]⟩
  rcases e with rfl|⟨z,b,rfl⟩
  · exact Or.inl ⟨by simpa using h.symm,rfl⟩
  · right
    have he : w ++ [a] = (x++z) ++ [b] := by simpa [List.append_assoc] using h
    have ha : a=b := by simpa using congrArg List.getLast? he
    subst b
    exact ⟨z,List.append_cancel_right he,rfl⟩

theorem using_snoc {P : List A → Prop} (w : List A) (hn : P [])
    (hs : ∀ w a, P w → P (w++[a])) : P w := by
  suffices aux : ∀ (xs ys : List A), P ys → P (ys++xs) by simpa using aux w [] hn
  intro xs
  induction xs with
  | nil => intro ys h; simpa using h
  | cons a xs ih =>
    intro ys h
    simpa [List.append_assoc] using ih (ys++[a]) (hs ys a h)

theorem cat_run (p q : DFA A) (w : List A) :
    (w.foldl (catStep p q) (catInit p q)).1 = w.foldl p.step p.init ∧
      (∀ z, (w.foldl (catStep p q) (catInit p q)).2 z = true ↔
        ∃ x y, w=x++y ∧ acc p x ∧ y.foldl q.step q.init = z) := by
  induction w using using_snoc with
  | hn =>
    refine ⟨rfl,?_⟩
    intro z
    change seed q (fun _ => false) (p.out p.init) z = true ↔ _
    rw [seed_ok]
    simp only [Bool.false_eq_true,false_or]
    constructor
    · rintro ⟨hp,rfl⟩
      exact ⟨[],[],rfl,hp,rfl⟩
    · rintro ⟨x,y,hw,hx,hy⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hw.symm
      exact ⟨hx,hy.symm⟩
  | hs w a ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    have hp := ih.1
    refine ⟨by simp [catStep,hp],?_⟩
    intro z
    change seed q (push q _ a) (p.out (p.step _ a)) z = true ↔ _
    rw [seed_ok,push_ok,hp]
    constructor
    · rintro (⟨t,ht,he⟩|⟨ha,rfl⟩)
      · obtain ⟨x,y,hxy,hx,hy⟩ := (ih.2 t).mp ht
        exact ⟨x,y++[a],by rw [hxy,List.append_assoc],hx,by simp [List.foldl_append,hy,he]⟩
      · exact ⟨w++[a],[],by simp,by simpa [acc,List.foldl_append] using ha,rfl⟩
    · rintro ⟨x,y,hy,hx,hyz⟩
      rcases snocCases hy with ⟨rfl,rfl⟩|⟨v,hw,rfl⟩
      · exact Or.inr ⟨by simpa [acc,List.foldl_append] using hx,hyz.symm⟩
      · exact Or.inl ⟨v.foldl q.step q.init,(ih.2 _).mpr ⟨x,v,hw,hx,rfl⟩,
          by simpa [List.foldl_append] using hyz⟩

theorem cat_ok (p q : DFA A) (w : List A) :
    acc (cat p q) w ↔ ∃ x y, w=x++y ∧ acc p x ∧ acc q y := by
  change hasAcc q (w.foldl (catStep p q) (catInit p q)).2 = true ↔ _
  rw [hasAcc_ok]
  constructor
  · rintro ⟨z,hz,he⟩
    obtain ⟨x,y,hw,hx,rfl⟩ := (cat_run p q w).2 z |>.mp hz
    exact ⟨x,y,hw,hx,he⟩
  · rintro ⟨x,y,hw,hx,hy⟩
    exact ⟨_,(cat_run p q w).2 _ |>.mpr ⟨x,y,hw,hx,rfl⟩,hy⟩

#print axioms cat_ok

inductive Star (p : DFA A) : List A → Prop
  | nil : Star p []
  | snoc {x y : List A} : Star p x → y ≠ [] → acc p y → Star p (x++y)

def starInit (p : DFA A) : Bool × (p.S → Bool) :=
  (true,seed p (fun _ => false) true)

def starStep (p : DFA A) (st : Bool × (p.S → Bool)) (a : A) : Bool × (p.S → Bool) :=
  let next := push p st.2 a
  let b := hasAcc p next
  (b,seed p next b)

def star (p : DFA A) : DFA A :=
  ⟨_,prod boolTable (powers p.tab),starInit p,starStep p,Prod.fst⟩

theorem star_run (p : DFA A) (w : List A) :
    ((w.foldl (starStep p) (starInit p)).1 = true ↔ Star p w) ∧
      (∀ z, (w.foldl (starStep p) (starInit p)).2 z = true ↔
        ∃ x y, w=x++y ∧ Star p x ∧ y.foldl p.step p.init = z) := by
  induction w using using_snoc with
  | hn =>
    refine ⟨by exact ⟨fun _ => Star.nil,fun _ => rfl⟩,?_⟩
    intro z
    change seed p (fun _ => false) true z = true ↔ _
    rw [seed_ok]
    simp only [Bool.false_eq_true,false_or,true_and]
    constructor
    · intro h
      exact ⟨[],[],rfl,Star.nil,h.symm⟩
    · rintro ⟨x,y,hw,hx,hy⟩
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hw.symm
      exact hy.symm
  | hs w a ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    let st := w.foldl (starStep p) (starInit p)
    let next := push p st.2 a
    have hd (z : p.S) : next z = true ↔
        ∃ x y, w++[a]=x++y ∧ Star p x ∧ y ≠ [] ∧ y.foldl p.step p.init=z := by
      change push p st.2 a z = true ↔ _
      rw [push_ok]
      constructor
      · rintro ⟨t,ht,he⟩
        obtain ⟨x,y,hxy,hx,hy⟩ := (ih.2 t).mp ht
        exact ⟨x,y++[a],by rw [hxy,List.append_assoc],hx,by simp,
          by simp [List.foldl_append,hy,he]⟩
      · rintro ⟨x,y,hy,hx,hn,hyz⟩
        rcases snocCases hy with ⟨_,rfl⟩|⟨v,hw,rfl⟩
        · contradiction
        · exact ⟨v.foldl p.step p.init,(ih.2 _).mpr ⟨x,v,hw,hx,rfl⟩,
            by simpa [List.foldl_append] using hyz⟩
    have hh : hasAcc p next = true ↔ Star p (w++[a]) := by
      rw [hasAcc_ok]
      constructor
      · rintro ⟨z,hz,he⟩
        obtain ⟨x,y,hw,hx,hn,rfl⟩ := (hd z).mp hz
        rw [hw]
        exact Star.snoc hx hn he
      · intro h
        generalize hi : w++[a] = l at h
        cases h with
        | nil => simp at hi
        | @snoc x y hx hn hy =>
          exact ⟨_,(hd _).mpr ⟨x,y,hi,hx,hn,rfl⟩,hy⟩
    refine ⟨hh,?_⟩
    intro z
    change seed p next (hasAcc p next) z = true ↔ _
    rw [seed_ok,hd,hh]
    constructor
    · rintro (⟨x,y,hw,hx,_,hy⟩|⟨hw,rfl⟩)
      · exact ⟨x,y,hw,hx,hy⟩
      · exact ⟨w++[a],[],by simp,hw,rfl⟩
    · rintro ⟨x,y,hw,hx,hy⟩
      by_cases hn : y=[]
      · subst y
        exact Or.inr ⟨by simpa [hw] using hx,hy.symm⟩
      · exact Or.inl ⟨x,y,hw,hx,hn,hy⟩

theorem star_ok (p : DFA A) (w : List A) : acc (star p) w ↔ Star p w :=
  (star_run p w).1

#print axioms star_ok

def sameBlanks (b : Nat) : DFA (RowSymbol A b × RowSymbol A b) :=
  ⟨_,boolTable,true,fun q a => q && isBlank a.1 && isBlank a.2,id⟩

theorem blankPair_correct (a : RowSymbol A b × RowSymbol A b) :
    (isBlank a.1 && isBlank a.2) = true ↔ a = (.blank,.blank) := by
  obtain ⟨x,y⟩ := a
  cases x <;> cases y <;> simp [isBlank]

theorem blankRun (w : List (RowSymbol A b × RowSymbol A b)) (q : Bool) :
    w.foldl (sameBlanks b).step q = (q && w.all (fun a => isBlank a.1 && isBlank a.2)) := by
  induction w generalizing q with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons,ih]; simp [sameBlanks,Bool.and_assoc]

theorem blanksExact (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (sameBlanks b) w ↔ ∃ n, w = List.replicate n (.blank,.blank) := by
  change w.foldl (sameBlanks b).step true = true ↔ _
  rw [blankRun,Bool.true_and]
  induction w with
  | nil => exact ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
  | cons a w ih =>
    rw [List.all_cons,Bool.and_eq_true,blankPair_correct,ih]
    constructor
    · rintro ⟨rfl,n,rfl⟩
      exact ⟨n+1,by simp [List.replicate_succ]⟩
    · rintro ⟨n,hn⟩
      cases n with
      | zero => simp at hn
      | succ n =>
        rw [List.replicate_succ] at hn
        obtain ⟨rfl,rfl⟩ := List.cons.inj hn
        exact ⟨rfl,n,rfl⟩

def sourceRelation (d : DFA (Option A × Option A)) (x y : List A) : Prop :=
  acc d (logicalConv x y)

theorem overlap_append (e : Encoding A C) {R : C → C → Prop}
    {u v : List (A × A)} {xs ys xs' ys' : List (Row C)}
    (h₁ : overlap e R u xs ys) (h₂ : overlap e R v xs' ys') :
    overlap e R (u++v) (xs++xs') (ys++ys') := by
  induction xs generalizing u ys with
  | nil =>
    cases ys <;> cases u <;> simp_all [overlap]
  | cons x xs ih =>
    cases ys with
    | nil => simp [overlap] at h₁
    | cons y ys =>
      rw [overlap] at h₁
      obtain ⟨w,hx,hy,hr,ht,hs,rfl,hw⟩ := h₁
      simp only [List.cons_append]
      rw [overlap]
      exact ⟨w++v,hx,hy,hr,ht,hs,List.append_assoc ..,ih hw⟩

theorem star_prepend (p : DFA A) {x y : List A}
    (hx : acc p x) (hn : x≠[]) (hy : Star p y) : Star p (x++y) := by
  induction hy with
  | nil => simpa using (show Star p ([]++x) from Star.snoc Star.nil hn hx)
  | @snoc z t hz ht ha ih =>
    rw [← List.append_assoc]
    exact Star.snoc ih ht ha

theorem overlapStar (d : DFA (Option A × Option A))
    (w : List (RowSymbol A b × RowSymbol A b)) :
    Star (overlapScanner b d) w ↔ ∃ xs ys, overlap (concrete b) (sourceRelation d) w xs ys := by
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[],[],trivial⟩
    | @snoc u v hu hn hv ih =>
      obtain ⟨xs,ys,hxy⟩ := ih
      obtain ⟨x,y,hx,hy,hs,ht,hr,rfl⟩ := (overlapScanner_exact d v).mp hv
      have hh : overlap (concrete b) (sourceRelation d) (middle (concrete b) x y) [x] [y] := by
        rw [overlap]
        exact ⟨[],hx,hy,hr,ht,hs,by simp,trivial⟩
      exact ⟨xs++[x],ys++[y],overlap_append _ hxy hh⟩
  · rintro ⟨xs,ys,h⟩
    induction xs generalizing ys w with
    | nil => cases ys <;> cases w <;> simp_all [overlap,Star.nil]
    | cons x xs ih =>
      cases ys with
      | nil => simp [overlap] at h
      | cons y ys =>
        rw [overlap] at h
        obtain ⟨v,hx,hy,hr,ht,hs,rfl,hv⟩ := h
        have hh := (overlapScanner_exact d _).mpr ⟨x,y,hx,hy,hs,ht,hr,rfl⟩
        have hn : middle (concrete b) x y ≠ [] := by
          change List.zip (encodeRow b x) (encodeRow b y) ≠ []
          rw [zip_rows x y hs]
          simp
        exact star_prepend _ hh hn (ih _ _ hv)

def directedCompiler [DecidableEq A] (b : Nat) (s : List A)
    (d : DFA (Option A × Option A)) : DFA (RowSymbol A b × RowSymbol A b) :=
  cat (sameBlanks b) (cat (initPairScanner b s)
    (cat (star (overlapScanner b d)) (cat (fullPairScanner b) (sameBlanks b))))

@[simp] theorem concrete_blank (b : Nat) :
    ((concrete b).blank : RowSymbol A b) = .blank := rfl

theorem directedCompiler_ok [DecidableEq A] (s : List A) (d : DFA (Option A × Option A))
    (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (directedCompiler b s d) w ↔ Grammar (concrete b) s (sourceRelation d) w := by
  simp only [directedCompiler,cat_ok,blanksExact,initialPairScanner_correct,star_ok,
    overlapStar,pairScanner_correct]
  constructor
  · rintro ⟨_,_,rfl,⟨a,rfl⟩,_,_,rfl,⟨u,hu,hp,ht,rfl⟩,v,_,rfl,
      ⟨xs,ys,hv⟩,_,_,rfl,⟨z,hz,hzt,rfl⟩,b',rfl⟩
    exact ⟨a,b',u,z,xs,ys,v,hu,hz,hp,ht,hzt,hv,by simp [List.append_assoc]⟩
  · rintro ⟨a,b',u,z,xs,ys,v,hu,hz,hp,ht,hzt,hv,rfl⟩
    refine ⟨_,_,by simp [List.append_assoc],⟨a,rfl⟩,_,_,rfl,⟨u,hu,hp,ht,rfl⟩,
      v,_,rfl,⟨xs,ys,hv⟩,_,_,rfl,⟨z,hz,hzt,rfl⟩,b',rfl⟩

#print axioms directedCompiler_ok
def symCompiler [DecidableEq A] (b : Nat) (s : List A) (d : DFA (Option A × Option A)) :
    DFA (RowSymbol A b × RowSymbol A b) :=
  either (directedCompiler b s d) (preMap (directedCompiler b s d) Prod.swap)

theorem map_zip_swap (x y : List A) :
    (List.zip x y).map Prod.swap = List.zip y x := by
  induction x generalizing y with
  | nil => cases y <;> rfl
  | cons a x ih => cases y <;> simp [ih]

def RawEdge [DecidableEq A] (b : Nat) (s : List A) (d : DFA (Option A × Option A))
    (x y : List (RowSymbol A b)) :=
  x.length = y.length ∧ acc (symCompiler b s d) (List.zip x y)

theorem rawEdge_iff [DecidableEq A] (s : List A) (d : DFA (Option A × Option A))
    (x y : List (RowSymbol A b)) :
    RawEdge b s d x y ↔
      PullbackEdge (concrete b) s (sourceRelation d) x y ∨
      PullbackEdge (concrete b) s (sourceRelation d) y x := by
  simp only [RawEdge,symCompiler,either_ok,preMap_ok,map_zip_swap,directedCompiler_ok]
  constructor
  · rintro ⟨hl,h|h⟩
    · exact Or.inl ((raw_bridge ..).mp ⟨hl,h⟩)
    · exact Or.inr ((raw_bridge ..).mp ⟨hl.symm,h⟩)
  · rintro (h|h)
    · obtain ⟨hl,hg⟩ := (raw_bridge ..).mpr h
      exact ⟨hl,Or.inl hg⟩
    · obtain ⟨hl,hg⟩ := (raw_bridge ..).mpr h
      exact ⟨hl.symm,Or.inr hg⟩

theorem collision_compiled [DecidableEq A] {s : List A}
    (d : DFA (Option A × Option A))
    (hn : ¬ ∃ t, TerminalAt (sourceRelation d) s t)
    (small : s.length ≤ b)
    (bound : ∀ x y, sourceRelation d x y → y.length ≤ x.length+b)
    (color : DFA (RowSymbol A b)) :
    ∃ x y, RawEdge b s d x y ∧
      x.foldl color.step color.init = y.foldl color.step color.init := by
  obtain ⟨x,y,⟨hl,hg⟩,he⟩ :=
    collision_on_grammar (concrete b) hn small bound (fun _ h => h) color
  exact ⟨x,y,⟨hl,(either_ok ..).mpr (Or.inl ((directedCompiler_ok s d _).mpr hg))⟩,he⟩

theorem compiled_loop_free [DecidableEq A] {s : List A} (d : DFA (Option A × Option A))
    {x : List (RowSymbol A b)} : ¬ RawEdge b s d x x := by
  classical
  intro h
  rcases (rawEdge_iff s d x x).mp h with h|h
  · exact no_loops _ h
  · exact no_loops _ h

#print axioms rawEdge_iff
#print axioms collision_compiled
#print axioms compiled_loop_free
end RawAssembly
