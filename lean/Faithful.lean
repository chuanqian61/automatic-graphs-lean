import Track
namespace BC73Raw
open Slots

def OpenExact (bs : List Block) (t : Nat) (op : Option Nat) : Prop :=
  ∀ l, op = some l ↔ ∃ b ∈ bs, b.l=l ∧ Before b t

def advance (t : Nat) (o : Option Nat) : Head → Option Nat
  | .outside => none
  | .begin => some t
  | .cont => o

theorem advance_exact {bs : List Block} (o : Ordered bs) (p : Positive bs)
    {t : Nat} {h : Head} (hh : headFor bs t h) {op : Option Nat} (e : OpenExact bs t op) :
    OpenExact bs (t+1) (advance t op h) := by
  intro l
  cases h with
  | outside =>
    constructor
    · intro h; contradiction
    · rintro ⟨b,hb,_,ht⟩
      exact False.elim ((after_head o p hh hb).mp ht)
  | begin =>
    constructor
    · intro he
      change some t = some l at he
      have he := Option.some.inj he
      obtain ⟨b,hb,hbl⟩ := hh
      exact ⟨b,hb,hbl.trans he,(after_head o p (show headFor bs t Head.begin from ⟨b,hb,hbl⟩) hb).mpr hbl⟩
    · rintro ⟨b,hb,hbl,ht⟩
      have hp := (after_head o p hh hb).mp ht
      simp [advance,← hbl,hp]
  | cont =>
    change op = some l ↔ _
    rw [e l]
    constructor
    · rintro ⟨b,hb,hbl,ht⟩
      exact ⟨b,hb,hbl,(after_head o p hh hb).mpr ht⟩
    · rintro ⟨b,hb,hbl,ht⟩
      exact ⟨b,hb,hbl,(after_head o p hh hb).mp ht⟩

def AllGood (g : Nat → Bool) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → g j = true

def BodyGood (g : Nat → Bool) (b : Block) : Prop := AllGood g b.l b.r

def ChildExact (bs : List Block) (g : Nat → Bool) (t : Nat)
    (x : Option (Nat × Bool)) : Prop :=
    OpenExact bs t (x.map Prod.fst) ∧
    ∀ l ok, x = some (l,ok) → (ok=true ↔ AllGood g l t)

def LastExact (bs : List Block) (g : Nat → Bool) (t : Nat) (x : Option Nat) : Prop :=
  ∀ l, x.any (fun j => decide (l ≤ j)) = true ↔
      ∃ b ∈ bs, b.r<t ∧ l≤b.l ∧ BodyGood g b

def StateExact (parent child : List Block) (g : Nat → Bool) (s : IndexState) : Prop :=
  OpenExact parent s.t s.parent ∧ ChildExact child g s.t s.child ∧ LastExact child g s.t s.last

theorem init_exact (parent child : List Block) (g : Nat → Bool) :
    StateExact parent child g indexInit := by
  simp [StateExact,OpenExact,ChildExact,LastExact,indexInit,Before]

theorem noGap (g : Nat → Bool) (l t : Nat) (le : l≤t) :
    AllGood g l (t+1) ↔ AllGood g l t ∧ g t = true := by
  constructor
  · intro h
    exact ⟨fun j a b => h j a (by omega),h t le (by omega)⟩
  · rintro ⟨h,e⟩ j a b
    by_cases r : j=t
    · rwa [r]
    · exact h j a (by omega)

theorem childAdvance_open (s : IndexState) (g : Bool) (k : Head) :
    (newChild s g k).map Prod.fst = advance s.t (s.child.map Prod.fst) k := by
  cases k <;> cases e : s.child <;> simp [newChild,advance,e]

theorem advance_child (s : IndexState) (gs : Nat → Bool) {bs : List Block}
    (o : Ordered bs) (p : Positive bs) {k : Head} (hh : headFor bs s.t k)
    (e : ChildExact bs gs s.t s.child) :
    ChildExact bs gs (s.t+1) (newChild s (gs s.t) k) := by
  refine ⟨by rw [childAdvance_open]; exact advance_exact o p hh e.1,?_⟩
  intro l ok hc
  cases k with
  | outside => contradiction
  | begin =>
    simp only [newChild,Option.some.injEq,Prod.mk.injEq] at hc
    obtain ⟨rfl,rfl⟩ := hc
    rw [noGap gs s.t s.t (Nat.le_refl _)]
    simp [AllGood] <;> omega
  | cont =>
    cases hc' : s.child with
    | none => simp [newChild,hc'] at hc
    | some b =>
      obtain ⟨l',ok'⟩ := b
      simp [newChild,hc'] at hc
      obtain ⟨rfl,rfl⟩ := hc
      have h' := (e.1 l').mp (by simp [hc'])
      obtain ⟨a,ha,hal,haB⟩ := h'
      have le : l'≤s.t := by unfold Before at haB; omega
      rw [noGap gs l' s.t le,Bool.and_eq_true,(e.2 _ _ hc')]

theorem child_end {bs : List Block} {s : IndexState} {gs : Nat → Bool}
    (o : Ordered bs) (p : Positive bs) (e : ChildExact bs gs s.t s.child)
    {k : Head} (hh : headFor bs s.t k) :
    (k ≠ .cont ∧ ∃ c, s.child=some (c,true)) ↔
      ∃ b ∈ bs, b.r=s.t ∧ BodyGood gs b := by
  constructor
  · rintro ⟨h, c, he⟩
    have hh' := (e.1 c).mp (by simp [he])
    obtain ⟨b,hb,lb,ht⟩ := hh'
    have rb := (end_head o p hh hb).mpr ⟨ht,h⟩
    refine ⟨b,hb,rb,?_⟩
    unfold BodyGood
    rw [rb,lb]
    exact (e.2 c true he).mp rfl
  · rintro ⟨b,hb,hr,hg⟩
    obtain ⟨hB,hk⟩ := (end_head o p hh hb).mp hr
    have he := (e.1 b.l).mpr ⟨b,hb,rfl,hB⟩
    cases h : s.child with
    | none => simp [h] at he
    | some a =>
      obtain ⟨c,g⟩ := a
      simp [h] at he
      subst c
      have hg' : g=true := (e.2 _ _ h).mpr (by simpa [BodyGood,hr] using hg)
      subst g
      exact ⟨hk,_,rfl⟩

theorem current_gt_previous {bs : List Block} (o : Ordered bs) (p : Positive bs)
    {c a : Block} (hc : c ∈ bs) (ha : a ∈ bs) {t : Nat} (h1 : Before c t) (h2 : a.r<t) :
    a.l < c.l := by
  have ap := p a ha
  by_cases hh : a.l<c.l
  · exact hh
  · have h : c=a := unique_between o hc ha (by omega) (by unfold Before at h1; omega)
    subst a
    unfold Before at h1
    omega

theorem advance_last (s : IndexState) (gs : Nat → Bool) {bs : List Block}
    (o : Ordered bs) (p : Positive bs)
    {k : Head} (hh : headFor bs s.t k)
    (e : ChildExact bs gs s.t s.child) (f : LastExact bs gs s.t s.last) :
    LastExact bs gs (s.t+1) (newLast s k) := by
  intro l
  by_cases hn : k ≠ .cont ∧ ∃ c, s.child=some (c,true)
  · obtain ⟨hk,c,hc⟩ := hn
    have pc : (k == .cont) = false := by cases k <;> simp [BEq.beq] at *
    have e' := (e.1 c).mp (by simp [hc])
    obtain ⟨a,ha,hal,hB⟩ := e'
    have ar := (end_head o p hh ha).mpr ⟨hB,hk⟩
    have ag : BodyGood gs a := by
      unfold BodyGood
      rw [hal,ar]
      exact (e.2 _ _ hc).mp rfl
    simp only [newLast,pc,Bool.false_eq_true,if_false,hc,Option.any,decide_eq_true_eq]
    constructor
    · exact fun hl => ⟨a,ha,by omega,by omega,ag⟩
    · rintro ⟨b,hb,br,bl,bg⟩
      by_cases eq : b.r=s.t
      · have he := before_unique (t:=s.t) o ha hb hB ((end_head o p hh hb).mp eq).1
        subst b
        omega
      · have h := current_gt_previous o p ha hb hB (by omega)
        omega
  · have hf : newLast s k = s.last := by
      unfold newLast
      cases k <;> simp [BEq.beq] at *
      · cases e2 : s.child with
        | none => simp [e2]
        | some b =>
          obtain ⟨c,b⟩ := b
          cases b <;> simp_all
      · cases e2 : s.child with
        | none => simp [e2]
        | some b =>
          obtain ⟨c,b⟩ := b
          cases b <;> simp_all
    rw [hf,f l]
    constructor
    · rintro ⟨b,hb,e,hl,hg⟩
      exact ⟨b,hb,by omega,hl,hg⟩
    · rintro ⟨b,hb,eb,hl,hg⟩
      have hne : b.r≠s.t := fun hr => hn ((child_end o p e hh).mpr ⟨b,hb,hr,hg⟩)
      exact ⟨b,hb,by omega,hl,hg⟩

theorem advance_exact_all (s : IndexState) (gs : Nat → Bool) {parent child : List Block}
    (po : Ordered parent) (pp : Positive parent) (co : Ordered child) (cp : Positive child)
    {h k : Head} (hm : headFor parent s.t h) (km : headFor child s.t k)
    (e : StateExact parent child gs s) :
    StateExact parent child gs (indexUpdate s h k (gs s.t)) :=
  ⟨advance_exact po pp hm e.1,advance_child s gs co cp km e.2.1,
    advance_last s gs co cp km e.2.1 e.2.2⟩

end BC73Raw

namespace BC73Raw
open Slots

def Qualifies (g : Nat → Bool) (b d : Block) : Prop :=
  b.l≤d.l ∧ d.r≤b.r ∧ span d < span b ∧ BodyGood g d

def EndWin (parent child : List Block) (g : Nat → Bool) (t : Nat) : Prop :=
  ∀ b ∈ parent, b.r=t → ∃ d ∈ child, Qualifies g b d

theorem cont_parent {s : IndexState} (e : OpenExact bs s.t s.parent) (h : headFor bs s.t .cont) :
    s.parent.isSome = true := by
  obtain ⟨b,hb,hl,hr⟩ := h
  have hf := (e b.l).mpr ⟨b,hb,rfl,hl,Nat.le_of_lt hr⟩
  simp [hf]

theorem cont_child (s : IndexState) (g : Nat → Bool)
    (e : ChildExact bs g s.t s.child) (h : headFor bs s.t .cont) :
    s.child.isSome = true := by
  obtain ⟨b,hb,hl,hr⟩ := h
  have hf := (e.1 b.l).mpr ⟨b,hb,rfl,hl,Nat.le_of_lt hr⟩
  cases he : s.child <;> simp [he] at hf ⊢

theorem cont_valid (s : IndexState) (g : Nat → Bool)
    (e : StateExact p c g s) {h k : Head} (hp : headFor p s.t h) (hc : headFor c s.t k) :
    legalCont s h k = true := by
  cases h <;> cases k <;> simp [legalCont,bne,BEq.beq,Bool.and_eq_true]
  all_goals first
    | exact cont_child _ _ e.2.1 hc
    | exact cont_parent e.1 hp
    | exact ⟨cont_parent e.1 hp,cont_child _ _ e.2.1 hc⟩

theorem endGood_exact (s : IndexState) (g : Nat → Bool) {bs : List Block}
    (o : Ordered bs) (p : Positive bs) (e : ChildExact bs g s.t s.child)
    {k : Head} (hm : headFor bs s.t k) (l : Nat) :
    ((k != .cont) && endGood s l) = true ↔
      ∃ b ∈ bs, b.r=s.t ∧ l<b.l ∧ BodyGood g b := by
  obtain ew | ew := Classical.em (k=.cont)
  · subst k
    constructor
    · simp [bne,BEq.beq]
    · rintro ⟨b,hb,hr,_,_⟩
      exact False.elim ((end_head o p hm hb).mp hr |>.2 rfl)
  · have hk : (k != .cont) = true := by cases k <;> simp [bne,BEq.beq] at *
    rw [hk,Bool.true_and]
    cases he : s.child with
    | none =>
      constructor
      · simp [endGood,he,Option.any]
      · rintro ⟨b,hb,hr,hl,hg⟩
        obtain ⟨x,hx⟩ := (child_end o p e hm).mpr ⟨b,hb,hr,hg⟩ |>.2
        rw [he] at hx
        contradiction
    | some ck =>
      obtain ⟨c,ok⟩ := ck
      simp only [endGood,he,Option.any,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨hl,hgood⟩
        obtain ⟨b,hb,hbl,hB⟩ := (e.1 c).mp (by simp [he])
        have hr := (end_head o p hm hb).mpr ⟨hB,ew⟩
        refine ⟨b,hb,hr,by omega,?_⟩
        unfold BodyGood
        rw [hr,hbl]
        exact (e.2 c ok he).mp hgood
      · rintro ⟨b,hb,hr,hl,hg⟩
        have ht := (e.1 b.l).mpr ⟨b,hb,rfl,(end_head o p hm hb).mp hr |>.1⟩
        have eq : c=b.l := by simpa [he] using ht
        exact ⟨by omega,(e.2 c ok he).mpr (by simpa [eq,← hr] using hg)⟩

theorem aim_guard (s : IndexState) (g : Nat → Bool) {parent child : List Block}
    (po : Ordered parent) (pp : Positive parent) (co : Ordered child) (cp : Positive child)
    {h k : Head} (hm : headFor parent s.t h) (km : headFor child s.t k)
    (e : StateExact parent child g s) :
    legalClose s h k = true ↔ EndWin parent child g s.t := by
  classical
  by_cases hh : h=.cont
  · subst h
    simp only [legalClose, BEq.beq, decide_true, if_true, true_iff]
    intro b hb ht
    exact False.elim ((end_head po pp hm hb).mp ht |>.2 rfl)
  · have hh' : (h == .cont) = false := by cases h <;> simp [BEq.beq] at *
    simp only [legalClose,hh', Bool.false_eq_true,if_false]
    cases hp : s.parent with
    | none =>
      simp only [Option.elim, true_iff]
      intro b hb ht
      have he := (e.1 b.l).mpr ⟨b,hb,rfl,(end_head po pp hm hb).mp ht |>.1⟩
      rw [hp] at he
      contradiction
    | some l =>
      obtain ⟨b,hb,bl,hB⟩ := (e.1 l).mp hp
      have br := (end_head po pp hm hb).mpr ⟨hB,hh⟩
      have bp := pp b hb
      simp only [Option.elim,oldGood,Bool.or_eq_true,e.2.2 l,endGood_exact s g co cp e.2.1 km]
      constructor
      · intro q a ha ar
        have h' := before_unique (t:=s.t) po hb ha hB ((end_head po pp hm ha).mp ar).1
        subst a
        rcases q with ⟨d,hd,dr,dl,gd⟩|⟨d,hd,dr,dl,gd⟩
        · have dp := cp d hd
          exact ⟨d,hd,by omega,by omega,by unfold span; omega,gd⟩
        · have dp := cp d hd
          exact ⟨d,hd,by omega,by omega,by unfold span; omega,gd⟩
      · intro q
        obtain ⟨d,hd,hl,hr,hspan,hg⟩ := q b hb br
        by_cases eq : d.r=s.t
        · right
          exact ⟨d,hd,eq,by unfold span at hspan; omega,hg⟩
        · left
          exact ⟨d,hd,by omega,by omega,hg⟩

#print axioms advance_exact_all
#print axioms aim_guard
end BC73Raw

namespace BC73Raw
open Slots Machines

theorem end_as_guard (s : IndexState) :
    indexOut s = legalClose s .outside .outside := by
  cases e : s.parent <;> simp [indexOut,legalClose,e,bne,BEq.beq]

def Schedule (p c : List Block) (g : Nat → Bool) (t : Nat) (w : List HeadTriple) : Prop :=
  ∀ j (hj : j<w.length), headFor p (t+j) w[j].1 ∧
    headFor c (t+j) w[j].2.1 ∧ w[j].2.2 = g (t+j)

theorem indexed_semantic (w : List HeadTriple) (s : IndexState) (g : Nat → Bool)
    {p c : List Block} (po : Ordered p) (pp : Positive p) (co : Ordered c) (cp : Positive c)
    (e : StateExact p c g s) (hw : Schedule p c g s.t w)
    (pend : headFor p (s.t+w.length) .outside) (cend : headFor c (s.t+w.length) .outside) :
    ((w.foldl callIndex (some s)).elim false indexOut = true) ↔
      ∀ t, s.t≤t → t≤s.t+w.length → EndWin p c g t := by
  induction w generalizing s with
  | nil =>
    simp only [List.foldl_nil,Option.elim,List.length_nil,Nat.add_zero] at *
    rw [end_as_guard,aim_guard s g po pp co cp pend cend e]
    constructor
    · intro h t lo hi
      rwa [show t=s.t by omega]
    · intro h
      exact h _ (Nat.le_refl _) (Nat.le_refl _)
  | cons a w ih =>
    obtain ⟨h,k,b⟩ := a
    have h0 := hw 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at h0
    obtain ⟨hp,hc,eq⟩ := h0
    subst b
    let z := indexUpdate s h k (g s.t)
    have hz : StateExact p c g z := advance_exact_all s g po pp co cp hp hc e
    have sch : Schedule p c g z.t w := by
      intro j hj
      have h' := hw (j+1) (by simp; omega)
      simp only [List.getElem_cons_succ] at h'
      simpa [z,indexUpdate,Nat.add_assoc,Nat.add_comm 1 j] using h'
    have ep : headFor p (z.t+w.length) .outside := by
      simpa [z,indexUpdate,List.length_cons,Nat.add_assoc,Nat.add_comm 1 w.length] using pend
    have ec : headFor c (z.t+w.length) .outside := by
      simpa [z,indexUpdate,List.length_cons,Nat.add_assoc,Nat.add_comm 1 w.length] using cend
    simp only [List.foldl_cons,callIndex,Option.some_bind,indexStep,cont_valid s g e hp hc,Bool.true_and]
    by_cases hs : legalClose s h k = true
    · simp only [hs,if_true]
      rw [ih z hz sch ep ec]
      constructor
      · intro hh t lo hi
        by_cases ht : t=s.t
        · rw [ht]; exact (aim_guard s g po pp co cp hp hc e).mp hs
        · apply hh t <;> simp [z,indexUpdate] at * <;> omega
      · intro hh t lo hi
        apply hh t <;> simp [z,indexUpdate] at * <;> omega
    · simp only [hs,if_false,fold_dead_index,Option.elim,Bool.false_eq_true,false_iff]
      intro hh
      exact hs ((aim_guard s g po pp co cp hp hc e).mpr (hh s.t (Nat.le_refl _) (by omega)))

theorem head_end (g : Groups A) : headFor (layoutBlocks g) (layoutSlots g).length .outside := by
  intro e
  obtain ⟨b,hb,hi⟩ := e
  have h := ((layoutShape g).1 b hb).2
  unfold inside at hi
  change b.r ≤ (layoutSlots g).length at h
  omega

def relationAt (d : DFA (Option A × Option A)) (gs ts : Groups A) (j : Nat) : Bool :=
  d.out ((sourceConv ((layoutRow gs).atSlot j) ((layoutRow ts).atSlot j)).foldl d.step d.init)

theorem schedule_layout (d : DFA (Option A × Option A)) (gs ts : Groups A) :
    Schedule (layoutBlocks gs) (layoutBlocks ts) (relationAt d gs ts) 0
      (((layoutSlots gs).zip (layoutSlots ts)).map (witnessedHead d)) := by
  intro j hj
  have hz : j<((layoutSlots gs).zip (layoutSlots ts)).length := by simpa using hj
  have j1 : j < (layoutSlots gs).length := by simp [List.length_zip] at hz; omega
  have j2 : j < (layoutSlots ts).length := by simp [List.length_zip] at hz; omega
  simp only [Nat.zero_add,List.getElem_map,List.getElem_zip,witnessedHead]
  refine ⟨headAt_layout _ _ j1, headAt_layout _ _ j2,?_⟩
  simp only [relationAt,layoutRow,payload_getElem j1,payload_getElem j2]

theorem paired_layout_links (d : DFA (Option A × Option A)) (gs ts : Groups A)
    (eq : (layoutSlots gs).length = (layoutSlots ts).length) :
    testSlots d (some blockInit) ((layoutSlots gs).zip (layoutSlots ts)) = true ↔
      Slots.Links (fun a b => Machines.acc d (sourceConv a b)) (layoutRow gs) (layoutRow ts) := by
  rw [indexed_slots]
  let w := ((layoutSlots gs).zip (layoutSlots ts)).map (witnessedHead d)
  have hw : w.length=(layoutSlots gs).length := by simp [w,eq]
  change ((w.foldl callIndex (some indexInit)).elim false indexOut = true) ↔ _
  rw [indexed_semantic w indexInit (relationAt d gs ts) (layoutShape gs).2
    (fun b hb => ((layoutShape gs).1 b hb).1) (layoutShape ts).2
    (fun b hb => ((layoutShape ts).1 b hb).1)
    (init_exact _ _ _) (schedule_layout _ _ _)
    (by simpa [indexInit,hw] using head_end gs)
    (by simpa [indexInit,hw,eq] using head_end ts)]
  simp only [indexInit,Nat.zero_add,hw]
  constructor
  · intro h
    refine ⟨eq,?_⟩
    intro b hb
    have br : b.r≤(layoutSlots gs).length := ((layoutShape gs).1 b hb).2
    simpa [Qualifies,BodyGood,AllGood,inside,relationAt,Machines.acc,and_imp] using h b.r (Nat.zero_le _) br b hb rfl
  · rintro ⟨_,h⟩ t _ _ b hb _
    simpa [Qualifies,BodyGood,AllGood,inside,relationAt,Machines.acc,and_imp] using h b hb

#print axioms paired_layout_links
end BC73Raw
