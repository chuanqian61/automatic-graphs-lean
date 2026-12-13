import FixedBlocks
import CliqueDecision
import Tape
import RawAssembly

/- Finite regular presentation of the instruction patterns. Source tape
   letters and exterior padding are distinguished at the type level. -/
namespace TapePatterns
open Machines

abbrev Symbol (Q G : Type) := G ⊕ (Q × G)
abbrev Column (Q G : Type) := Option (Symbol Q G) × Option (Symbol Q G)

def plain (g : G) : Option (Symbol Q G) := some (.inl g)
def head (q : Q) (g : G) : Option (Symbol Q G) := some (.inr (q,g))

def neutral [DecidableEq G] (a : Column Q G) : Bool :=
  match a with
  | (some (.inl a),some (.inl b)) => decide (a=b)
  | _ => false

def allNeutral [DecidableEq G] : DFA (Column Q G) :=
  ⟨Bool,FixedBlocks.binaryAlphabet,true,fun s a => s && neutral a,id⟩

theorem neutral_correct [DecidableEq G] (w : List (Column Q G)) :
    acc allNeutral w ↔ ∀ a ∈ w, neutral a = true := by
  have hh : ∀ s : Bool, w.foldl (fun s a => s && neutral a) s = true ↔
      s = true ∧ ∀ a ∈ w, neutral a = true := by
    induction w with
    | nil => simp
    | cons a w ih =>
      intro s
      simp only [List.foldl_cons,ih,Bool.and_eq_true,List.mem_cons]
      constructor
      · rintro ⟨⟨hs,ha⟩,hw⟩
        exact ⟨hs,fun x hx => hx.elim (fun h => h.symm ▸ ha) (hw x)⟩
      · rintro ⟨hs,hw⟩
        exact ⟨⟨hs,hw _ (Or.inl rfl)⟩,fun x hx => hw _ (Or.inr hx)⟩
  change w.foldl (fun s a => s && neutral a) true = true ↔ _
  rw [hh]
  simp


def wordStep [DecidableEq A] (n : Nat) (s : Option (FixedBlocks.Buffer A (n+1))) (a : A) :
    Option (FixedBlocks.Buffer A (n+1)) :=
  match s with
  | none => none
  | some r =>
    match h : r.val with
    | [] => none
    | b::t => if a=b then some ⟨t,by have hr := r.property; rw [h] at hr; simp at hr; omega⟩ else none

def wordOut (n : Nat) (s : Option (FixedBlocks.Buffer A (n+1))) : Bool :=
  match s with
  | none => false
  | some r => r.val.isEmpty

def wordDFA (a : Table A) (p : List A) : DFA A :=
  let _ := a.eq
  ⟨Option (FixedBlocks.Buffer A (p.length+1)),
    FixedBlocks.optional (FixedBlocks.short a (p.length+1)),
    some ⟨p,by omega⟩,wordStep p.length,wordOut p.length⟩

theorem word_dead [DecidableEq A] (n : Nat) (p : List A) :
    p.foldl (wordStep n) none = none := by
  induction p with
  | nil => rfl
  | cons a p hp => exact hp

theorem word_fold [DecidableEq A] (n : Nat) (w : List A) (r : FixedBlocks.Buffer A (n+1)) :
    wordOut n (w.foldl (wordStep n) (some r)) = true ↔ w = r.val := by
  induction w generalizing r with
  | nil => simp [wordOut,List.isEmpty_iff,List.nil_eq]
  | cons a w ih =>
    obtain ⟨l,hl⟩ := r
    cases l with
    | nil => simp [wordStep,word_dead,wordOut]
    | cons b l =>
      by_cases h : a=b
      · subst a
        change wordOut n (w.foldl (wordStep n) (wordStep n (some ⟨b::l,hl⟩) b)) = true ↔ _
        simp only [wordStep,if_pos rfl, List.cons.injEq,true_and]
        exact ih _
      · simp [wordStep,h,word_dead,wordOut]

theorem exactWord (a : Table A) (p w : List A) :
    acc (wordDFA a p) w ↔ w = p := by
  let _ := a.eq
  exact word_fold _ _ ⟨p,by omega⟩

def voidDFA : DFA A :=
  ⟨Bool, FixedBlocks.binaryAlphabet,false,fun _ _ => false,id⟩

def unions : List (DFA A) → DFA A
  | [] => voidDFA
  | d::l => RawAssembly.either d (unions l)

theorem unionsOk (ds : List (DFA A)) (w : List A) :
    acc (unions ds) w ↔ ∃ d ∈ ds, acc d w := by
  induction ds with
  | nil =>
    have h : ∀ s : Bool, w.foldl (fun _ (_ : A) => false) s = false ∨ w = [] := by
      intro s
      cases w with
      | nil => exact Or.inr rfl
      | cons a t =>
        left
        change t.foldl (fun _ (_ : A) => false) false = false
        induction t with
        | nil => rfl
        | cons b l ih => exact ih
    change w.foldl _ false = true ↔ _
    rcases h false with ht | e
    · simp [unions,voidDFA,ht]
    · simp [e]
  | cons d ds ih =>
    rw [unions,RawAssembly.either_ok,ih]
    constructor
    · rintro (h|⟨e,he,ha⟩)
      · exact ⟨d,by simp,h⟩
      · exact ⟨e,by simp [he],ha⟩
    · rintro ⟨e,he,ha⟩
      rcases List.mem_cons.mp he with he | he
      · exact Or.inl (he ▸ ha)
      · exact Or.inr ⟨e,he,ha⟩

def allow (d : DFA A) (a : Table A) (b : Bool) := if b then d else wordDFA a []

def regPattern (α : Table (Column Q G)) [DecidableEq G]
    (pre post : Bool) (pat : List (Column Q G)) : DFA (Column Q G) :=
  RawAssembly.cat (allow allNeutral α pre) (RawAssembly.cat (wordDFA α pat) (allow allNeutral α post))

theorem allowed_correct (d : DFA A) (a : Table A) (b : Bool) (w : List A) :
    acc (allow d a b) w ↔ if b then acc d w else w = [] := by
  cases b <;> simp [allow,exactWord]

theorem regPattern_correct (α : Table (Column Q G)) [DecidableEq G]
    (pre post : Bool) (pat w : List (Column Q G)) :
    acc (regPattern α pre post pat) w ↔
    ∃ x y, w = x++pat++y ∧
      (if pre then ∀ a ∈ x, neutral a = true else x = []) ∧
      (if post then ∀ a ∈ y, neutral a = true else y = []) := by
  simp only [regPattern,RawAssembly.cat_ok,exactWord,allowed_correct]
  cases pre <;> cases post <;> simp only [Bool.false_eq_true,if_false,if_true,neutral_correct]
  all_goals
    constructor
    · rintro ⟨x,z,h,hx,p,y,hz,rfl,hy⟩
      exact ⟨x,y,by simp [h,hz,List.append_assoc],hx,hy⟩
    · rintro ⟨x,y,h,hx,hy⟩
      exact ⟨x,pat++y,by simpa [List.append_assoc] using h,hx,pat,y,rfl,rfl,hy⟩


def alphabetSum (a : Table A) (b : Table B) : Table (A ⊕ B) := by
  let _ := a.eq
  let _ := b.eq
  refine ⟨a.values.map Sum.inl ++ b.values.map Sum.inr,?_,inferInstance⟩
  intro x
  cases x with
  | inl x => exact List.mem_append_left _ (List.mem_map_of_mem (a.all x))
  | inr x => exact List.mem_append_right _ (List.mem_map_of_mem (b.all x))

def symbolAlphabet (q : Table Q) (g : Table G) : Table (Symbol Q G) :=
  alphabetSum g (prod q g)

def colAlphabet (q : Table Q) (g : Table G) : Table (Column Q G) :=
  let a := FixedBlocks.optional (symbolAlphabet q g)
  prod a a

inductive Edit (Q G : Type)
  | stay (q q' : Q) (a e : G)
  | lower (q q' : Q) (a e d : G)
  | boundary (q q' : Q) (a e : G)
  | raise (q q' : Q) (a e d : G)
  | extend (q q' : Q) (a e b : G)

def Edit.pre : Edit Q G → Bool
  | .boundary .. => false
  | _ => true

def Edit.post : Edit Q G → Bool
  | .extend .. => false
  | _ => true

def Edit.pattern : Edit Q G → List (Column Q G)
  | .stay q q' a e => [(head q a,head q' e)]
  | .lower q q' a e d => [(plain d,head q' d),(head q a,plain e)]
  | .boundary q q' a e => [(head q a,head q' e)]
  | .raise q q' a e d => [(head q a,plain e),(plain d,head q' d)]
  | .extend q q' a e b => [(head q a,plain e),(none,head q' b)]

def fromAct (g : Table G) (m : Tape.Machine Q G) (q : Q) (a : G) : List (Edit Q G) :=
  match m.act q a with
  | none => []
  | some (q',e,.stay) => [.stay q q' a e]
  | some (q',e,.left) => .boundary q q' a e :: g.values.map (.lower q q' a e)
  | some (q',e,.right) => .extend q q' a e m.blank :: g.values.map (.raise q q' a e)

def allEdits (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : List (Edit Q G) :=
  q.values.flatMap (fun s => g.values.flatMap (fromAct g m s))

def Edit.real (m : Tape.Machine Q G) : Edit Q G → Prop
  | .stay q q' a e => m.act q a = some (q',e,.stay)
  | .lower q q' a e _ | .boundary q q' a e => m.act q a = some (q',e,.left)
  | .raise q q' a e _ => m.act q a = some (q',e,.right)
  | .extend q q' a e b => m.act q a = some (q',e,.right) ∧ b = m.blank

theorem actual_edits (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (t : Edit Q G) :
    t ∈ allEdits q g m ↔ t.real m := by
  simp only [allEdits,List.mem_flatMap]
  constructor
  · rintro ⟨q0,_,a0,_,ht⟩
    unfold fromAct at ht
    cases hm : m.act q0 a0 with
    | none => simp [hm] at ht
    | some entry =>
      obtain ⟨q1,a1,d⟩ := entry
      cases d
      · simp [hm] at ht
        rcases ht with rfl | ⟨u,_,rfl⟩ <;> simp [Edit.real,hm]
      · simp [hm] at ht
        subst t
        exact hm
      · simp [hm] at ht
        rcases ht with rfl | ⟨u,_,rfl⟩ <;> simp [Edit.real,hm]
  · intro ht
    cases t with
    | stay q0 q1 a0 e => exact ⟨q0,q.all _,a0,g.all _,by simp [fromAct,show m.act q0 a0 = _ from ht]⟩
    | lower q0 q1 a0 e d => exact ⟨q0,q.all _,a0,g.all _,by simp [fromAct,show m.act q0 a0 = _ from ht,g.all d]⟩
    | boundary q0 q1 a0 e => exact ⟨q0,q.all _,a0,g.all _,by simp [fromAct,show m.act q0 a0 = _ from ht]⟩
    | raise q0 q1 a0 e d => exact ⟨q0,q.all _,a0,g.all _,by simp [fromAct,show m.act q0 a0 = _ from ht,g.all d]⟩
    | extend q0 q1 a0 e b =>
      obtain ⟨hm,rfl⟩ := ht
      exact ⟨q0,q.all _,a0,g.all _,by simp [fromAct,hm]⟩

def stepDFA (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : DFA (Column Q G) :=
  let _ := g.eq
  unions ((allEdits q g m).map (fun x => regPattern (colAlphabet q g) x.pre x.post x.pattern))

theorem stepDFA_pattern (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (w : List (Column Q G)) :
    acc (stepDFA q g m) w ↔
      let _ := g.eq
      ∃ x : Edit Q G, x.real m ∧ ∃ l r,
        w=l++x.pattern++r ∧ (if x.pre then ∀ a ∈ l, neutral a = true else l=[]) ∧
        (if x.post then ∀ a ∈ r, neutral a = true else r=[]) := by
  let _ := g.eq
  simp only [stepDFA,unionsOk,List.mem_map]
  constructor
  · rintro ⟨_,⟨e,he,rfl⟩,hh⟩
    exact ⟨e,(actual_edits q g m e).mp he,(regPattern_correct ..).mp hh⟩
  · rintro ⟨e,he,hh⟩
    exact ⟨_,⟨e,(actual_edits q g m e).mpr he,rfl⟩,(regPattern_correct ..).mpr hh⟩


def neutralCols (l : List G) : List (Column Q G) :=
  l.map (fun g => (plain g,plain g))

theorem neutral_shape [DecidableEq G] (w : List (Column Q G)) :
    (∀ a ∈ w, neutral a = true) ↔ ∃ l, w = neutralCols l := by
  constructor
  · intro h
    induction w with
    | nil => exact ⟨[],rfl⟩
    | cons a w ih =>
      have hn := h a (by simp)
      obtain ⟨l,rfl⟩ := ih (fun a ha => h a (by simp [ha]))
      rcases a with ⟨x,y⟩
      cases x <;> cases y <;> simp [neutral] at hn
      rename_i x y
      cases x <;> cases y <;> simp [neutral] at hn
      subst_vars
      exact ⟨_::l,rfl⟩
  · rintro ⟨l,rfl⟩ a ha
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp ha
    simp [neutral,plain]

theorem zipPad_projections (u v : List A) :
    (zipPad u v).filterMap Prod.fst = u ∧ (zipPad u v).filterMap Prod.snd = v := by
  cases u with
  | nil =>
    cases v with
    | nil => simp [zipPad]
    | cons b bs =>
      rw [zipPad]
      obtain ⟨h₁,h₂⟩ := zipPad_projections ([] : List A) bs
      simp [h₁,h₂]
  | cons a as =>
    cases v with
    | nil =>
      rw [zipPad]
      obtain ⟨h₁,h₂⟩ := zipPad_projections as ([] : List A)
      simp [h₁,h₂]
    | cons b bs =>
      rw [zipPad]
      obtain ⟨h₁,h₂⟩ := zipPad_projections as bs
      simp [h₁,h₂]
termination_by u.length+v.length

theorem prepend_neutral (l : List G) (x y : List (Symbol Q G)) :
    zipPad (l.map Sum.inl++x) (l.map Sum.inl++y) = neutralCols l ++ zipPad x y := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons,List.cons_append,zipPad,neutralCols,plain]
    rw [ih]
    rfl

theorem neutral_ends (l : List G) :
    zipPad (l.map (Sum.inl (β:=Q×G))) (l.map Sum.inl) = neutralCols l := by
  have h := prepend_neutral (Q:=Q) l [] []
  simpa [zipPad] using h

theorem neutral_proj (l : List G) :
    ((neutralCols (Q:=Q) l).filterMap Prod.fst = l.map Sum.inl) ∧
    ((neutralCols (Q:=Q) l).filterMap Prod.snd = l.map Sum.inl) := by
  rw [←neutral_ends l]
  exact zipPad_projections .. 

theorem logicalConv_eq (x y : List A) : RawOverlap.logicalConv x y = zipPad x y := by
  cases x with
  | nil =>
    cases y with
    | nil => simp [RawOverlap.logicalConv,zipPad]
    | cons b bs =>
      simp only [RawOverlap.logicalConv,List.length_nil,List.length_cons,Nat.zero_max,List.range_succ_eq_map,
        List.map_cons,List.map_map,Function.comp_def,List.getElem?_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,zipPad]
      have ih := logicalConv_eq ([] : List A) bs
      simp [RawOverlap.logicalConv] at ih
      rw [ih]
  | cons a as =>
    cases y with
    | nil =>
      simp only [RawOverlap.logicalConv,List.length_nil,List.length_cons,Nat.max_zero,List.range_succ_eq_map,
        List.map_cons,List.map_map,Function.comp_def,List.getElem?_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,zipPad]
      have ih := logicalConv_eq as ([] : List A)
      simp [RawOverlap.logicalConv] at ih
      rw [ih]
    | cons b bs =>
      simp only [RawOverlap.logicalConv,List.length_cons,Nat.succ_eq_add_one,Nat.add_max_add_right,
        List.range_succ_eq_map,List.map_cons,List.map_map,Function.comp_def,List.getElem?_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,zipPad]
      change (some a,some b) :: RawOverlap.logicalConv as bs = _
      rw [logicalConv_eq as bs]
termination_by x.length+y.length


theorem actual_source_sound (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (x y : List (Symbol Q G))
    (h : acc (stepDFA q g m) (RawOverlap.logicalConv x y)) :
    ∃ c c', x = Tape.encode c ∧ y = Tape.encode c' ∧ Tape.next m c = some c' := by
  let _ := g.eq
  obtain ⟨e,hr,l,r,he,hpre,hpost⟩ := (stepDFA_pattern ..).mp h
  rw [logicalConv_eq] at he
  have hp : ∃ u, l = neutralCols u := by
    cases h : e.pre
    · exact ⟨[],by simpa [h,neutralCols] using hpre⟩
    · exact (neutral_shape l).mp (by simpa [h] using hpre)
  have hq : ∃ u, r = neutralCols u := by
    cases h : e.post
    · exact ⟨[],by simpa [h,neutralCols] using hpost⟩
    · exact (neutral_shape r).mp (by simpa [h] using hpost)
  obtain ⟨pre,rfl⟩ := hp
  obtain ⟨post,rfl⟩ := hq
  obtain ⟨hx,hy⟩ := zipPad_projections x y
  rw [he] at hx hy
  simp only [List.filterMap_append,(neutral_proj pre).1,(neutral_proj pre).2,
    (neutral_proj post).1,(neutral_proj post).2] at hx hy
  cases e with
  | stay qa qb a b =>
    let c : Tape.Config Q G := ⟨pre.reverse,qa,a,post⟩
    let d := Tape.applyMove m c qb b .stay
    refine ⟨c,d,?_,?_,?_⟩
    · simpa [Tape.encode,c,Edit.pattern,head] using hx.symm
    · simpa [Tape.encode,c,d,Tape.applyMove,Edit.pattern,head] using hy.symm
    · simp [Tape.next,c,d,show m.act qa a = _ from hr]
  | lower qa qb a b d =>
    let c : Tape.Config Q G := ⟨d::pre.reverse,qa,a,post⟩
    let z := Tape.applyMove m c qb b .left
    refine ⟨c,z,?_,?_,?_⟩
    · simpa [Tape.encode,c,Edit.pattern,head,plain,List.map_append,List.append_assoc] using hx.symm
    · simpa [Tape.encode,c,z,Tape.applyMove,Edit.pattern,head,plain] using hy.symm
    · simp [Tape.next,c,z,show m.act qa a = _ from hr]
  | boundary qa qb a b =>
    have hpre' : pre = [] := by simpa [Edit.pre,neutralCols] using hpre
    subst pre
    let c : Tape.Config Q G := ⟨[],qa,a,post⟩
    let d := Tape.applyMove m c qb b .left
    refine ⟨c,d,?_,?_,?_⟩
    · simpa [Tape.encode,c,Edit.pattern,head] using hx.symm
    · simpa [Tape.encode,c,d,Tape.applyMove,Edit.pattern,head] using hy.symm
    · simp [Tape.next,c,d,show m.act qa a = _ from hr]
  | raise qa qb a b d =>
    let c : Tape.Config Q G := ⟨pre.reverse,qa,a,d::post⟩
    let z := Tape.applyMove m c qb b .right
    refine ⟨c,z,?_,?_,?_⟩
    · simpa [Tape.encode,c,Edit.pattern,head,plain] using hx.symm
    · simpa [Tape.encode,c,z,Tape.applyMove,Edit.pattern,head,plain,List.map_append,List.append_assoc] using hy.symm
    · simp [Tape.next,c,z,show m.act qa a = _ from hr]
  | extend qa qb a b d =>
    have hpost' : post = [] := by simpa [Edit.post,neutralCols] using hpost
    subst post
    obtain ⟨hact,rfl⟩ := hr
    let c : Tape.Config Q G := ⟨pre.reverse,qa,a,[]⟩
    let z := Tape.applyMove m c qb b .right
    refine ⟨c,z,?_,?_,?_⟩
    · simpa [Tape.encode,c,Edit.pattern,head,plain] using hx.symm
    · simpa [Tape.encode,c,z,Tape.applyMove,Edit.pattern,head,plain,List.map_append,List.append_assoc] using hy.symm
    · simp [Tape.next,c,z,hact]

theorem accepts_edit (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (e : Edit Q G)
    (he : e.real m) (pre post : List G) (hp : e.pre = false → pre=[])
    (hq : e.post = false → post=[]) :
    acc (stepDFA q g m) (neutralCols pre ++ e.pattern ++ neutralCols post) := by
  let _ := g.eq
  apply (stepDFA_pattern ..).mpr
  refine ⟨e,he,neutralCols pre,neutralCols post,rfl,?_,?_⟩
  · cases h : e.pre
    · simp [hp h,neutralCols]
    · exact (neutral_shape _).mpr ⟨pre,rfl⟩
  · cases h : e.post
    · simp [hq h,neutralCols]
    · exact (neutral_shape _).mpr ⟨post,rfl⟩

theorem actual_source_complete (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (c c' : Tape.Config Q G) (hc : Tape.next m c = some c') :
    acc (stepDFA q g m) (RawOverlap.logicalConv (Tape.encode c) (Tape.encode c')) := by
  obtain ⟨l,s,a,r⟩ := c
  simp only [Tape.next] at hc
  cases he : m.act s a with
  | none =>
    change (m.act s a).map _ = _ at hc
    simp [he] at hc
  | some o =>
    obtain ⟨t,e,d⟩ := o
    change (m.act s a).map _ = _ at hc
    rw [he] at hc
    have ht : Tape.applyMove m ⟨l,s,a,r⟩ t e d = c' := Option.some.inj hc
    subst c'
    rw [logicalConv_eq]
    cases d with
    | stay =>
      have hx := accepts_edit q g m (.stay s t a e) he l.reverse r (by simp [Edit.pre]) (by simp [Edit.post])
      simpa [-List.map_reverse,← List.map_reverse,Tape.encode,Tape.applyMove,prepend_neutral,zipPad,neutral_ends,Edit.pattern,head] using hx
    | left =>
      cases l with
      | nil =>
        have hx := accepts_edit q g m (.boundary s t a e) he [] r (by simp) (by simp [Edit.post])
        simpa [-List.map_reverse,← List.map_reverse,Tape.encode,Tape.applyMove,prepend_neutral,zipPad,neutral_ends,Edit.pattern,head,neutralCols] using hx
      | cons b l =>
        have hx := accepts_edit q g m (.lower s t a e b) he l.reverse r (by simp [Edit.pre]) (by simp [Edit.post])
        simpa [-List.map_reverse,← List.map_reverse,Tape.encode,Tape.applyMove,prepend_neutral,zipPad,neutral_ends,Edit.pattern,head,plain,List.map_append,List.append_assoc] using hx
    | right =>
      cases r with
      | nil =>
        have hx := accepts_edit q g m (.extend s t a e m.blank) ⟨he,rfl⟩ l.reverse [] (by simp [Edit.pre]) (by simp)
        simpa [-List.map_reverse,← List.map_reverse,Tape.encode,Tape.applyMove,prepend_neutral,zipPad,neutral_ends,Edit.pattern,head,plain,neutralCols,List.map_append,List.append_assoc] using hx
      | cons b r =>
        have hx := accepts_edit q g m (.raise s t a e b) he l.reverse r (by simp [Edit.pre]) (by simp [Edit.post])
        simpa [-List.map_reverse,← List.map_reverse,Tape.encode,Tape.applyMove,prepend_neutral,zipPad,neutral_ends,Edit.pattern,head,plain,List.map_append,List.append_assoc] using hx

theorem source_step_iff (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (x y : List (Symbol Q G)) :
    acc (stepDFA q g m) (RawOverlap.logicalConv x y) ↔
      ∃ c c', x = Tape.encode c ∧ y = Tape.encode c' ∧ Tape.next m c = some c' := by
  constructor
  · exact actual_source_sound q g m x y
  · rintro ⟨c,c',rfl,rfl,h⟩
    exact actual_source_complete q g m c c' h


def allBy (p : A → Bool) : DFA A :=
  ⟨Bool,FixedBlocks.binaryAlphabet,true,fun s a => s && p a,id⟩

theorem allBy_correct (p : A → Bool) (w : List A) :
    acc (allBy p) w ↔ ∀ a ∈ w, p a = true := by
  have hh : ∀ s : Bool, w.foldl (fun s a => s && p a) s = true ↔
      s = true ∧ ∀ a ∈ w, p a = true := by
    induction w with
    | nil => simp
    | cons a w ih =>
      intro s
      simp only [List.foldl_cons,ih,Bool.and_eq_true,List.mem_cons]
      constructor
      · rintro ⟨⟨hs,ha⟩,hw⟩
        exact ⟨hs,fun x hx => hx.elim (fun h => h.symm ▸ ha) (hw x)⟩
      · rintro ⟨hs,hw⟩
        exact ⟨⟨hs,hw _ (Or.inl rfl)⟩,fun x hx => hw _ (Or.inr hx)⟩
  change w.foldl (fun s a => s && p a) true = true ↔ _
  rw [hh]
  simp

def bare : Symbol Q G → Bool
  | .inl _ => true
  | .inr _ => false

theorem bare_characterized (w : List (Symbol Q G)) :
    acc (allBy bare) w ↔ ∃ l : List G, w = l.map Sum.inl := by
  rw [allBy_correct]
  constructor
  · intro h
    induction w with
    | nil => exact ⟨[],rfl⟩
    | cons a w ih =>
      have ha := h a (by simp)
      obtain ⟨l,rfl⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      cases a with
      | inl g => exact ⟨g::l,rfl⟩
      | inr t => simp [bare] at ha
  · rintro ⟨l,rfl⟩ a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    rfl

def configDFA (q : Table Q) (g : Table G) : DFA (Symbol Q G) :=
  let head := unions ((q.values.flatMap (fun x => g.values.map (fun a => .inr (x,a)))).map
    (fun x => wordDFA (symbolAlphabet q g) [x]))
  RawAssembly.cat (allBy bare) (RawAssembly.cat head (allBy bare))

theorem configuration_word (q : Table Q) (g : Table G) (w : List (Symbol Q G)) :
    acc (configDFA q g) w ↔ ∃ c : Tape.Config Q G, w = Tape.encode c := by
  simp only [configDFA,RawAssembly.cat_ok,bare_characterized,unionsOk,List.mem_map,
    List.mem_flatMap,exactWord]
  constructor
  · rintro ⟨l,r,hw,⟨p,rfl⟩,h,t,hr,⟨_,⟨_,⟨s,_,a,_,rfl⟩,rfl⟩,ha⟩,⟨b,rfl⟩⟩
    rw [(exactWord ..).mp ha] at hr
    refine ⟨⟨p.reverse,s,a,b⟩,?_⟩
    simp [Tape.encode,hw,hr]
  · rintro ⟨⟨l,s,a,r⟩,rfl⟩
    refine ⟨l.reverse.map Sum.inl, .inr (s,a) :: r.map Sum.inl,rfl,⟨l.reverse,rfl⟩,
      [.inr (s,a)],r.map Sum.inl,rfl,?_,⟨r,rfl⟩⟩
    exact ⟨_,⟨_,⟨s,q.all _,a,g.all _,rfl⟩,rfl⟩,(exactWord ..).mpr rfl⟩

def startDFA (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : DFA (Symbol Q G) :=
  wordDFA (symbolAlphabet q g) (Tape.encode (Tape.start m))

theorem start_word (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (w : List (Symbol Q G)) :
    acc (startDFA q g m) w ↔ w = Tape.encode (Tape.start m) := exactWord .. 

theorem encode_config_inj (x y : Tape.Config Q G) (h : Tape.encode x = Tape.encode y) : x = y := by
  have hh := congrArg (Tape.decodeAux []) h
  rw [Tape.recover,Tape.recover] at hh
  exact Option.some.inj hh

theorem source_step_on_config (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (x y : Tape.Config Q G) :
    acc (stepDFA q g m) (RawOverlap.logicalConv (Tape.encode x) (Tape.encode y)) ↔
      Tape.next m x = some y := by
  constructor
  · intro h
    obtain ⟨c,c',he,hf,hs⟩ := (source_step_iff ..).mp h
    rw [←encode_config_inj _ _ he, ←encode_config_inj _ _ hf] at hs
    exact hs
  · exact actual_source_complete q g m x y

end TapePatterns
