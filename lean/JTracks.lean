import TapePatterns
import RawGrammar
namespace JTracks
open Machines TapePatterns RawAssembly RawScanners
variable {A B Q G : Type}

def bindD (d : DFA B) (f : A → List B) : DFA A :=
  ⟨_,d.tab,d.init,fun s a => (f a).foldl d.step s,d.out⟩

theorem bind_ok (d : DFA B) (f : A → List B) (w : List A) :
    acc (bindD d f) w ↔ acc d (w.flatMap f) := by
  have hh (s : d.S) : w.foldl (bindD d f).step s = (w.flatMap f).foldl d.step s := by
    induction w generalizing s with
    | nil => rfl
    | cons a w ih => rw [List.foldl_cons,ih,List.flatMap_cons,List.foldl_append];rfl
  unfold acc
  rw [hh]
  rfl

def pad (l : List A) (n : Nat) := (List.range n).map (fun i => l[i]?)

theorem pad_inj {l m : List A} {n : Nat} (hl : l.length≤n) (hm : m.length≤n)
    (h : pad l n=pad m n) : l=m := by
  have hm' := congrArg (List.filterMap id) h
  simp only [pad,List.filterMap_map,Function.comp_def,id,RawDegree.extract _ n hl,
    RawDegree.extract _ n hm] at hm'
  exact hm'

theorem closedPad (l : List A) (n : Nat) : pad l (l.length+n)=l.map some ++ List.replicate n none := by
  induction l with
  | nil =>
    simp only [pad,List.length_nil,Nat.zero_add,List.getElem?_nil,List.map_nil,List.nil_append]
    exact List.map_const.trans (by simp)
  | cons a l ih =>
    simp only [List.length_cons,Nat.succ_add,pad,List.range_succ_eq_map,List.map_cons,
      List.getElem?_cons_zero,List.map_map,Function.comp_def,List.getElem?_cons_succ,List.cons_append]
    rw [← show (List.range (l.length+n)).map (fun i => l[i]?) = _ from ih]

def canonical : DFA (Option A) := cat (allBy Option.isSome) (allBy Option.isNone)
theorem canonical_ok (w : List (Option A)) :
    acc canonical w ↔ ∃ l : List A, l.length ≤ w.length ∧ w=pad l w.length := by
  have h1 (u : List (Option A)) : acc (allBy Option.isSome) u ↔ ∃ l : List A, u=l.map some := by
    rw [allBy_correct]
    induction u with
    | nil => exact ⟨fun _ => ⟨[],rfl⟩,fun _ a h => by cases h⟩
    | cons a u ih =>
      constructor
      · intro h
        have h' := h a (by simp)
        obtain ⟨l,hl⟩ := ih.mp (fun x hx => h x (List.mem_cons_of_mem _ hx))
        cases a with
        | none => contradiction
        | some b => exact ⟨b::l,by simp [hl]⟩
      · rintro ⟨l,h⟩ x hx
        rw [h] at hx
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hx
        rfl
  have h2 (u : List (Option A)) : acc (allBy Option.isNone) u ↔ ∃ n, u=List.replicate n none := by
    rw [allBy_correct]
    constructor
    · intro h
      induction u with
      | nil => exact ⟨0,rfl⟩
      | cons a u ih =>
        obtain ⟨n,rfl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        have h' := h a (by simp)
        cases a with
        | none => exact ⟨n+1,List.replicate_succ.symm⟩
        | some b => contradiction
    · rintro ⟨n,rfl⟩ x hx
      simp at hx
      simp [hx]
  simp only [canonical,cat_ok,h1,h2]
  constructor
  · rintro ⟨u,v,rfl,⟨l,rfl⟩,⟨n,rfl⟩⟩
    exact ⟨l,by simp,by simp [closedPad]⟩
  · rintro ⟨l,hl,h⟩
    refine ⟨_,_,?_,⟨l,rfl⟩,⟨w.length-l.length,rfl⟩⟩
    rw [←closedPad,Nat.add_sub_of_le hl]; exact h

def skip : Option A × Option A → List (Option A × Option A)
  | (none,none) => []
  | p => [p]

def paired (d : DFA (Option A × Option A)) :=
  conj (preMap canonical Prod.fst) (conj (preMap canonical Prod.snd) (bindD d skip))

theorem packed {w : List (Option A × Option A)} {x y : List A}
    (hx : x.length≤w.length) (hy : y.length≤w.length)
    (ha : w.map Prod.fst=pad x w.length) (hb : w.map Prod.snd=pad y w.length) :
    w.flatMap skip = RawOverlap.logicalConv x y := by
  have hh : w = (List.range w.length).map (fun i => (x[i]?,y[i]?)) := by
    refine (RawGrammar.zip_eq w).symm.trans ?_
    rw [ha,hb]
    exact RawOverlap.zip_maps .. 
  conv => lhs;arg 2;rw [hh]
  rw [List.flatMap_map]
  have he : (fun i => skip (x[i]?,y[i]?)) = RawOverlap.packedAt x y := by
    funext i;unfold RawOverlap.packedAt; cases x[i]? <;> cases y[i]? <;>rfl
  rw [he]
  exact RawOverlap.packed_eq_logical x y w.length (Nat.max_le.mpr ⟨hx,hy⟩)

theorem paired_ok (d : DFA (Option A × Option A)) (w : List (Option A × Option A)) :
    acc (paired d) w ↔ ∃ x y : List A, x.length≤w.length ∧ y.length≤w.length ∧
    w.map Prod.fst=pad x w.length ∧ w.map Prod.snd=pad y w.length ∧ acc d (RawOverlap.logicalConv x y) := by
  simp only [paired,both,preMap_ok,canonical_ok,List.length_map,bind_ok]
  constructor
  · rintro ⟨⟨x,hx,ha⟩,⟨y,hy,hb⟩,hd⟩
    exact ⟨x,y,hx,hy,ha,hb,by rwa [packed hx hy ha hb] at hd⟩
  · rintro ⟨x,y,hx,hy,ha,hb,hd⟩
    exact ⟨⟨x,hx,ha⟩,⟨y,hy,hb⟩,by rwa [packed hx hy ha hb]⟩

def padded (d : DFA A) := conj canonical (bindD d Option.toList)

theorem padded_spec (l : List A) (n : Nat) (h : l.length≤n) :
    (pad l n).flatMap Option.toList = l := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [closedPad,List.flatMap_append]
  have hn : (List.replicate m (none : Option A)).flatMap Option.toList=[] := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,ih]
  rw [hn,List.append_nil]
  clear h
  induction l <;> simp_all

theorem padded_ok (d : DFA A) (w : List (Option A)) :
    acc (padded d) w ↔ ∃ l, l.length≤w.length ∧ w=pad l w.length ∧ acc d l := by
  simp only [padded,both,canonical_ok,bind_ok]
  constructor
  · rintro ⟨⟨l,hl,h⟩,hd⟩
    exact ⟨l,hl,h,by rwa [h,padded_spec l _ hl] at hd⟩
  · rintro ⟨l,hl,h,hd⟩
    exact ⟨⟨l,hl,h⟩,by rwa [h,padded_spec l _ hl]⟩

def side (t : Table (Symbol Q G)) (e : Bool) :=
  conj (allBy bare) (if e then wordDFA t [] else
    { wordDFA t [] with out := fun s => !(wordDFA t []).out s })

theorem side_ok (t : Table (Symbol Q G)) (e : Bool) (w : List (Symbol Q G)) :
    acc (side t e) w ↔ ∃ l : List G, w=l.map Sum.inl ∧ l.isEmpty=e := by
  have neg : acc { wordDFA t [] with out := fun s => !(wordDFA t []).out s } w ↔ w≠[] := by
    rw [Ne,← exactWord t [] w]
    simp [acc]
  rw [side,both,bare_characterized]
  cases e <;> simp only [Bool.false_eq_true,if_true,if_false,neg,exactWord]
  · constructor
    · rintro ⟨⟨l,rfl⟩,h⟩;exact ⟨l,rfl,by simpa using h⟩
    · rintro ⟨l,rfl,h⟩;exact ⟨⟨l,rfl⟩,by simpa using h⟩
  · constructor
    · rintro ⟨⟨l,rfl⟩,h⟩;exact ⟨l,rfl,by simpa using h⟩
    · rintro ⟨l,rfl,h⟩;exact ⟨⟨l,rfl⟩,by simpa using h⟩

def marked (t : Table (Symbol Q G)) (g : RevTape.Label Q G) :=
  cat (side t g.2.2.1) (cat (wordDFA t [.inr (g.1,g.2.1)]) (side t g.2.2.2))

theorem marked_ok (t : Table (Symbol Q G)) (g : RevTape.Label Q G) (w : List (Symbol Q G)) :
    acc (marked t g) w ↔ ∃ s : Tape.Config Q G, w=Tape.encode s ∧ RevTape.label s=g := by
  obtain ⟨q,h,l,r⟩ := g
  simp only [marked,cat_ok,exactWord,side_ok]
  constructor
  · rintro ⟨a,b,rfl,⟨u,rfl,rfl⟩,c,d,rfl,rfl,⟨v,rfl,rfl⟩⟩
    exact ⟨⟨u.reverse,q,h,v⟩,by simp [Tape.encode],by simp [RevTape.label]⟩
  · rintro ⟨⟨u,a,b,v⟩,rfl,ha⟩
    simp only [RevTape.label,Prod.mk.injEq] at ha
    obtain ⟨rfl,rfl,rfl,rfl⟩ := ha
    exact ⟨_,_,rfl,⟨u.reverse,rfl,by simp⟩,_,_,rfl,rfl,⟨v,rfl,rfl⟩⟩

def checkLabel (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (b : RevTape.Label Q G) :=
  conj (paired (stepDFA q g m)) (preMap (padded (marked (symbolAlphabet q g) b)) Prod.fst)

theorem checkLabel_ok (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (b : RevTape.Label Q G)
    (w : List (Column Q G)) :
    acc (checkLabel q g m b) w ↔ ∃ s t, Tape.width s ≤ w.length ∧ Tape.width t ≤ w.length ∧
      w.map Prod.fst=pad (Tape.encode s) w.length ∧ w.map Prod.snd=pad (Tape.encode t) w.length ∧
      Tape.next m s=some t ∧ RevTape.label s=b := by
  simp only [checkLabel,both,paired_ok,source_step_iff,preMap_ok,padded_ok,marked_ok,List.length_map]
  constructor
  · rintro ⟨⟨x,y,hx,hy,ha,hb,s,t,rfl,rfl,he⟩,z,hz,hc,u,rfl,hu⟩
    have eq := encode_config_inj _ _ (pad_inj hx hz (ha.symm.trans hc))
    subst u
    exact ⟨s,t,by rwa [Tape.len] at hx,by rwa [Tape.len] at hy,ha,hb,he,hu⟩
  · rintro ⟨s,t,hx,hy,ha,hb,he,hu⟩
    exact ⟨⟨_,_,by rw [Tape.len];exact hx,by rw [Tape.len];exact hy,ha,hb,s,t,rfl,rfl,he⟩,
      _,by rw [Tape.len];exact hx,ha,s,rfl,hu⟩

def allLabels (q : Table Q) (g : Table G) : Table (RevTape.Label Q G) :=
  prod q (prod g (prod RawScanners.boolTable RawScanners.boolTable))

def someD (t : Table A) (p : A → DFA B) : DFA B := unions (t.values.map p)

theorem someD_ok (t : Table A) (p : A → DFA B) (w : List B) :
    acc (someD t p) w ↔ ∃ x,acc (p x) w := by
  rw [someD,unionsOk]
  constructor
  · rintro ⟨d,hd,h⟩; obtain ⟨x,_,rfl⟩ := List.mem_map.mp hd; exact ⟨x,h⟩
  · rintro ⟨x,h⟩;exact ⟨_,List.mem_map.mpr ⟨x,t.all x,rfl⟩,h⟩

def flag (p : Bool) : DFA A := ⟨Bool,RawScanners.boolTable,p,fun s _ => s,id⟩
theorem flag_ok (p : Bool) (w : List A) : acc (flag p) w ↔ p=true := by
  have h (b : Bool) : w.foldl (fun s _ => s) b=b := by induction w <;> simp_all
  exact iff_of_eq (congrArg (·=true) (h p))

def stationary (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (check : Bool) :=
  let _ := q.eq
  let _ := g.eq
  conj (allBy (fun a : Column Q G => decide (a.1=a.2)))
    (preMap (padded (someD (allLabels q g) (fun l => conj (marked (symbolAlphabet q g) l)
      (flag (!check || (m.act l.1 l.2.1).isSome))))) Prod.fst)

theorem next_ok (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    (m.act s.q s.head).isSome = true ↔ Tape.next m s ≠ none := by
  unfold Tape.next
  cases (m.act s.q s.head) <;> simp

theorem stationary_ok (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (check : Bool)
    (w : List (Column Q G)) :
    acc (stationary q g m check) w ↔ ∃ s, Tape.width s ≤ w.length ∧
      w.map Prod.fst=pad (Tape.encode s) w.length ∧ w.map Prod.snd=pad (Tape.encode s) w.length ∧
      (check=true → Tape.next m s≠none) := by
  let _ := q.eq
  let _ := g.eq
  simp only [stationary,both,allBy_correct,decide_eq_true_eq,preMap_ok,padded_ok,
    List.length_map,someD_ok,marked_ok,flag_ok,Bool.or_eq_true,Bool.not_eq_true']
  rw [←List.map_inj_left]
  constructor
  · rintro ⟨he,x,hx,ha,b,⟨s,rfl,rfl⟩,hc⟩
    exact ⟨s,by rwa [Tape.len] at hx,ha,he.symm.trans ha,fun ht => (next_ok m s).mp
      (hc.resolve_left (by simp [ht]))⟩
  · rintro ⟨s,hw,ha,hb,h⟩
    refine ⟨ha.trans hb.symm,_,by rw [Tape.len];exact hw,ha,_,⟨s,rfl,rfl⟩,?_⟩
    cases check
    · exact Or.inl rfl
    · exact Or.inr ((next_ok m s).mpr (h rfl))

#print axioms checkLabel_ok
#print axioms stationary_ok
end JTracks
