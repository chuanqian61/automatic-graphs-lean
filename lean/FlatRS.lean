import FlatEmpty
import PrimConvolution
import PrimParse

namespace FlatRS
set_option maxHeartbeats 500000
set_option pp.proofs false
open Machines Primrec
abbrev I := FlatEmpty.Image
abbrev Rect := I × I
abbrev Input := I × I × List Rect
abbrev Words := List Bool × List Bool

def join (d : I) := PrimWire.asImage d
def relation (d : I) := deserializeDFA SerializedReductions.binaryPairs (join d)
def unary (d : I) := deserializeDFA boolTable (join d)
def payload (l : List Rect) := l.map (fun ab => (unary ab.1,unary ab.2))

def nstate (d : I) := d.1+1

def rectCount (l : List Rect) := l.foldl (fun n ab => n * (nstate ab.1 * nstate ab.2)) 1
def legalCount := (legalPairDFA Bool).tab.values.length
abbrev Pair := I × I
def pD (b : Bool) (p : Pair) := if b then within (unary p.1) (eqDFA boolTable) else relation p.1
def qD (b : Bool) (p : Pair) := if b then within (unary p.1) (relation p.2) else relation p.2
def src (x : Input) : Pair := (x.1,x.2.1)
def pN (b : Bool) (p : Pair) := if b then nstate p.1 * nstate p.1 * 2 else nstate p.1
def qN (b : Bool) (p : Pair) := if b then nstate p.1 * nstate p.1 * nstate p.2 else nstate p.2
def limit (b : Bool) (x : Input) := legalCount * ((pN b (src x) + qN b (src x)) * rectCount x.2.2)
def vBoth (p : Pair) (uv : Words) := PrimConvolution.vertex p.1 uv.1 && PrimConvolution.vertex p.1 uv.2
def pEval (b : Bool) (p : Pair) (uv : Words) :=
  if b then vBoth p uv && decide (uv.1 = uv.2) else PrimConvolution.edge p.1 uv.1 uv.2
def qEval (b : Bool) (p : Pair) (uv : Words) :=
  if b then vBoth p uv && PrimConvolution.edge p.2 uv.1 uv.2 else PrimConvolution.edge p.2 uv.1 uv.2

theorem pEval_ok (b : Bool) (p : Pair) (u v : List Bool) : pEval b p (u,v) = true ↔ acc (pD b p) (zipPad u v) := by
  cases b <;> simp [pEval,vBoth,pD,within_zip,eqDFA_zip,PrimConvolution.edge_correct,PrimConvolution.vertex_correct,unary,relation,join,and_assoc]
theorem qEval_ok (b : Bool) (p : Pair) (u v : List Bool) : qEval b p (u,v) = true ↔ acc (qD b p) (zipPad u v) := by
  cases b <;> simp [qEval,vBoth,qD,within_zip,PrimConvolution.edge_correct,PrimConvolution.vertex_correct,unary,relation,join,and_assoc]

def rectHit (uv : Words) (l : List Rect) :=
  l.foldl (fun hit ab => hit || (PrimConvolution.vertex ab.1 uv.1 &&
    PrimConvolution.vertex ab.2 uv.2)) false

def bad (b : Bool) (x : Input) (uv : Words) : Bool :=
  let h := rectHit uv x.2.2
  (pEval b (src x) uv && !h) ||
    (qEval b (src x) uv && h)

def bit (n : Nat) : Bool := n == 0
def words (n : Nat) := (FlatEmpty.words [0,1] n).map (List.map bit)

def valid (b : Bool) (x : Input) : Bool :=
  let l := words (limit b x)
  let ps := l.flatMap (fun v => l.map (fun w => (v,w)))
  !(ps.foldl (fun a uv => a || bad b x uv) false)

theorem rectCount_prim : Primrec rectCount := by
  have h : Primrec (fun p : Nat × Rect => p.1 * (nstate p.2.1 * nstate p.2.2)) :=
    nat_mul.comp fst (nat_mul.comp (succ.comp (fst.comp (fst.comp snd))) (succ.comp (fst.comp (snd.comp snd))))
  exact list_foldl .id (const 1) (h.comp₂ Primrec₂.right)

theorem nstate_prim : Primrec nstate := succ.comp fst
theorem src_prim : Primrec src := fst.pair (fst.comp snd)
theorem pN_prim (b : Bool) : Primrec (pN b) := by
  cases b
  · exact nstate_prim.comp fst
  · exact nat_mul.comp (nat_mul.comp (nstate_prim.comp fst) (nstate_prim.comp fst)) (const 2)
theorem qN_prim (b : Bool) : Primrec (qN b) := by
  cases b
  · exact nstate_prim.comp snd
  · exact nat_mul.comp (nat_mul.comp (nstate_prim.comp fst) (nstate_prim.comp fst)) (nstate_prim.comp snd)
theorem limit_prim (b : Bool) : Primrec (limit b) :=
  nat_mul.comp (const legalCount) <| nat_mul.comp
    ((nat_add.comp (pN_prim b) (qN_prim b)).comp src_prim)
    (rectCount_prim.comp (snd.comp snd))

theorem vBoth_prim : Primrec₂ vBoth := by
  unfold Primrec₂ vBoth
  exact Primrec.and.comp (PrimConvolution.vertex_prim.comp (fst.comp fst) (fst.comp snd))
    (PrimConvolution.vertex_prim.comp (fst.comp fst) (snd.comp snd))

theorem pEval_prim (b : Bool) : Primrec₂ (pEval b) := by
  unfold Primrec₂ pEval
  cases b
  · simp only [Bool.false_eq_true, if_false]
    have h : Primrec (fun p : Pair × Words => (p.1.1,p.2)) := (fst.comp fst).pair snd
    exact (PrimConvolution.edge_prim.comp h).of_eq (fun _ => rfl)
  · simp only [if_true]
    have h : Primrec (fun p : Pair × Words => decide (p.2.1 = p.2.2)) :=
      Primrec.eq.comp (fst.comp snd) (snd.comp snd)
    have hh : Primrec (fun p : Pair × Words => vBoth p.1 p.2) := vBoth_prim
    exact Primrec.and.comp hh h
theorem qEval_prim (b : Bool) : Primrec₂ (qEval b) := by
  have h : Primrec (fun p : Pair × Words => (p.1.2,p.2)) := (snd.comp fst).pair snd
  have he : Primrec (fun p : Pair × Words => PrimConvolution.edge p.1.2 p.2.1 p.2.2) :=
    (PrimConvolution.edge_prim.comp h).of_eq (fun _ => rfl)
  unfold Primrec₂ qEval
  cases b
  · simp only [Bool.false_eq_true, if_false]
    exact he
  · simp only [if_true]
    have hh : Primrec (fun p : Pair × Words => vBoth p.1 p.2) := vBoth_prim
    exact Primrec.and.comp hh he

theorem rectHit_prim : Primrec₂ rectHit := by
  have h₁ : Primrec₂ (fun (p : Words × List Rect) (r : Bool × Rect) =>
      PrimConvolution.vertex r.2.1 p.1.1) :=
    PrimConvolution.vertex_prim.comp₂ ((fst.comp snd).comp₂ Primrec₂.right)
      ((fst.comp fst).comp₂ Primrec₂.left)
  have h₂ : Primrec₂ (fun (p : Words × List Rect) (r : Bool × Rect) =>
      PrimConvolution.vertex r.2.2 p.1.2) :=
    PrimConvolution.vertex_prim.comp₂ ((snd.comp snd).comp₂ Primrec₂.right)
      ((snd.comp fst).comp₂ Primrec₂.left)
  exact (list_foldl snd (const false) (FlatEmpty.or_prim.comp₂ (fst.comp₂ Primrec₂.right)
    (Primrec.and.comp₂ h₁ h₂))).to₂

set_option maxHeartbeats 1500000 in
theorem bad_prim (b : Bool) : Primrec₂ (bad b) := by
  unfold Primrec₂ bad
  have h : Primrec (fun p : Input × Words => rectHit p.2 p.1.2.2) :=
    rectHit_prim.comp snd (snd.comp (snd.comp fst))
  have h1 := (pEval_prim b).comp (src_prim.comp fst) (snd : Primrec (@Prod.snd Input Words))
  have h2 := (qEval_prim b).comp (src_prim.comp fst) (snd : Primrec (@Prod.snd Input Words))
  exact (FlatEmpty.or_prim.comp (Primrec.and.comp h1 (Primrec.not.comp h))
    (Primrec.and.comp h2 h))

theorem words_prim : Primrec words := by
  have hb : Primrec bit := (Primrec.beq.comp .id (const (0 : Nat)))
  exact list_map (FlatEmpty.words_prim.comp (const [0,1]) .id) <|
    (list_map snd (hb.comp₂ Primrec₂.right)).to₂

def pairWords (l : List (List Bool)) := l.flatMap (fun v => l.map (fun w => (v,w)))
theorem pairWords_prim : Primrec pairWords := by
  have h : Primrec (fun x : (List (List Bool) × List Bool) × List Bool => (x.1.2,x.2)) :=
    (snd.comp fst).pair snd
  have hm : Primrec (fun x : List (List Bool) × List Bool => x.1.map (fun w => (x.2,w))) :=
    (list_map fst h.to₂).of_eq (fun _ => rfl)
  exact (list_flatMap .id hm.to₂).of_eq (fun _ => rfl)

theorem valid_prim (b : Bool) : Primrec (valid b) := by
  have hw := words_prim.comp (limit_prim b)
  have hp := pairWords_prim.comp hw
  have ha : Primrec₂ (fun x : Input => fun r : Bool × Words => r.1 || bad b x r.2) :=
    FlatEmpty.or_prim.comp₂ (fst.comp₂ Primrec₂.right)
      ((bad_prim b).comp₂ Primrec₂.left (snd.comp₂ Primrec₂.right))
  have hf := list_foldl hp (const false) ha
  exact (Primrec.not.comp hf).of_eq (fun _ => rfl)

theorem words_eq (n : Nat) : words n = Machines.words boolTable n := by
  have h : ([0,1] : List Nat) = boolTable.values.map (alphabetIndex boolTable) := rfl
  rw [words,h,FlatEmpty.words_eq,List.map_map]
  have hw : List.map bit ∘ List.map (alphabetIndex boolTable) = id := by
    funext l
    simp only [Function.comp_apply,List.map_map]
    have hf : bit ∘ alphabetIndex boolTable = id := by
      funext b
      cases b <;> rfl
    simp [hf]
  rw [hw,List.map_id]

theorem rectHit_correct (uv : Words) (l : List Rect) :
    rectHit uv l = true ↔ ∃ r ∈ payload l, acc r.1 uv.1 ∧ acc r.2 uv.2 := by
  simp only [rectHit,FlatEmpty.foldOr,Bool.false_eq_true,false_or,Bool.and_eq_true,payload,List.mem_map]
  simp only [PrimConvolution.vertex_correct]
  constructor
  · rintro ⟨r,hr,h⟩
    exact ⟨_,⟨r,hr,rfl⟩,h⟩
  · rintro ⟨r,⟨r',hr',rfl⟩,h⟩
    exact ⟨r',hr',h⟩

def badLeft (b : Bool) (x : Input) :=
  conj (legalPairDFA Bool) (conj (pD b (src x)) (complement (rectangles (payload x.2.2))))

def badRight (b : Bool) (x : Input) :=
  conj (legalPairDFA Bool) (conj (qD b (src x)) (rectangles (payload x.2.2)))

theorem nstate_decode (a : Table A) (d : I) :
    (deserializeDFA a (join d)).tab.values.length = nstate d := by
  simp [deserializeDFA,IndexedDFA.runDFA,finTable,join,PrimWire.asImage,nstate]

theorem len_conj (p q : DFA A) :
    (conj p q).tab.values.length = p.tab.values.length * q.tab.values.length := by
  simp [conj,prod,List.length_flatMap]

theorem len_disj (p q : DFA A) :
    (disj p q).tab.values.length = p.tab.values.length * q.tab.values.length := len_conj p q

theorem rectCount_cons (r : Rect) (l : List Rect) :
    rectCount (r::l) = (nstate r.1 * nstate r.2) * rectCount l := by
  have H (l : List Rect) (a b : Nat) :
      l.foldl (fun n ab => n * (nstate ab.1 * nstate ab.2)) (a*b) =
      a * l.foldl (fun n ab => n * (nstate ab.1 * nstate ab.2)) b := by
    induction l generalizing b with
    | nil => rfl
    | cons r l ih =>
      simp only [List.foldl_cons]
      rw [Nat.mul_assoc,ih]
  unfold rectCount
  simp only [List.foldl_cons,Nat.one_mul]
  simpa using H l (nstate r.1 * nstate r.2) 1

theorem rectCount_correct (l : List Rect) :
    (rectangles (payload l)).tab.values.length = rectCount l := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    change (disj (rectangle (unary r.1) (unary r.2)) (rectangles (payload l))).tab.values.length = _
    rw [len_disj,ih,rectCount_cons,rectangle,len_conj]
    change (unary r.1).tab.values.length * (unary r.2).tab.values.length * _ = _
    rw [unary,unary,nstate_decode,nstate_decode]

theorem lengthWithin (v : DFA Bool) (e : DFA (PadPair Bool)) :
    (within v e).tab.values.length = v.tab.values.length * v.tab.values.length * e.tab.values.length := by
  rw [within,len_conj,rectangle,len_conj]
  rfl

theorem pCount (b : Bool) (p : Pair) : (pD b p).tab.values.length = pN b p := by
  cases b
  · exact nstate_decode SerializedReductions.binaryPairs p.1
  · change (within (unary p.1) (eqDFA boolTable)).tab.values.length = nstate p.1 * nstate p.1 * 2
    rw [lengthWithin,unary,nstate_decode]
    rfl
theorem qCount (b : Bool) (p : Pair) : (qD b p).tab.values.length = qN b p := by
  cases b
  · exact nstate_decode SerializedReductions.binaryPairs p.2
  · change (within (unary p.1) (relation p.2)).tab.values.length = nstate p.1 * nstate p.1 * nstate p.2
    rw [lengthWithin,unary,nstate_decode,relation,nstate_decode]

theorem leftBound (b : Bool) (x : Input) : (badLeft b x).tab.values.length ≤ limit b x := by
  rw [badLeft,len_conj,len_conj]
  change legalCount * ((pD b (src x)).tab.values.length * (rectangles (payload x.2.2)).tab.values.length) ≤ _
  rw [pCount,rectCount_correct,limit]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  exact Nat.le_add_right _ _

theorem rightBound (b : Bool) (x : Input) : (badRight b x).tab.values.length ≤ limit b x := by
  rw [badRight,len_conj,len_conj,qCount,rectCount_correct,limit]
  change legalCount * _ ≤ legalCount * _
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_right
  exact Nat.le_add_left _ _

theorem badZip (b : Bool) (x : Input) (u v : List Bool) :
    bad b x (u,v) = true ↔ acc (badLeft b x) (zipPad u v) ∨ acc (badRight b x) (zipPad u v) := by
  have h : acc (legalPairDFA Bool) (zipPad u v) :=
    (legalPairDFA_correct _).mpr ⟨u,v,rfl⟩
  simp only [bad,badLeft,badRight,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,pEval_ok,qEval_ok,both,h,true_and,complement_ok,rectangles_zip]
  rw [rectHit_correct]

theorem badIff (b : Bool) (x : Input) :
    (∃ u v, bad b x (u,v) = true) ↔ ¬ recognizedSep (pD b (src x)) (qD b (src x)) (payload x.2.2) := by
  simp only [bad,Bool.or_eq_true,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
    pEval_ok,qEval_ok,rectHit_correct]
  constructor
  · rintro ⟨u,v,h₁|h₂⟩ hs
    · exact h₁.2 (hs.1 u v h₁.1)
    · exact hs.2 u v h₂.1 h₂.2
  · intro hn
    by_contra hn'
    apply hn
    constructor
    · intro u v hu
      by_contra h
      exact hn' ⟨u,v,Or.inl ⟨hu,h⟩⟩
    · intro u v hu hv
      exact hn' ⟨u,v,Or.inr ⟨hu,hv⟩⟩

theorem zipBounds (u v : List A) : u.length ≤ (zipPad u v).length ∧ v.length ≤ (zipPad u v).length := by
  induction u generalizing v with
  | nil =>
    induction v with
    | nil => simp [zipPad]
    | cons b v ih => simpa [zipPad] using Nat.succ_le_succ ih.2
  | cons a u ih =>
    cases v with
    | nil => simpa [zipPad] using Nat.succ_le_succ (ih []).1
    | cons b v => simpa [zipPad] using And.intro (Nat.succ_le_succ (ih v).1) (Nat.succ_le_succ (ih v).2)

theorem boundedBad (b : Bool) (x : Input) (hh : ∃ u v, bad b x (u,v) = true) :
    ∃ u v, u.length ≤ limit b x ∧ v.length ≤ limit b x ∧ bad b x (u,v) = true := by
  obtain ⟨u,v,h⟩ := hh
  rcases (badZip b x u v).mp h with hl|hr
  · obtain ⟨w,hw,hwlen⟩ := short_word (badLeft b x) _ hl
    have hlegal := (both ..).mp hw |>.1
    obtain ⟨u',v',rfl⟩ := (legalPairDFA_correct _).mp hlegal
    have hb := Nat.le_trans (Nat.le_of_lt hwlen) (leftBound b x)
    exact ⟨u',v',(zipBounds u' v').1.trans hb,(zipBounds u' v').2.trans hb,(badZip ..).mpr (Or.inl hw)⟩
  · obtain ⟨w,hw,hwlen⟩ := short_word (badRight b x) _ hr
    have hlegal := (both ..).mp hw |>.1
    obtain ⟨u',v',rfl⟩ := (legalPairDFA_correct _).mp hlegal
    have hb := Nat.le_trans (Nat.le_of_lt hwlen) (rightBound b x)
    exact ⟨u',v',(zipBounds u' v').1.trans hb,(zipBounds u' v').2.trans hb,(badZip ..).mpr (Or.inr hw)⟩

theorem valid_correct (b : Bool) (x : Input) :
    valid b x = true ↔ recognizedSep (pD b (src x)) (qD b (src x)) (payload x.2.2) := by
  have h : (∃ uv ∈ (words (limit b x)).flatMap (fun v => (words (limit b x)).map (fun w => (v,w))),
      bad b x uv = true) ↔ ∃ u v, bad b x (u,v) = true := by
    constructor
    · rintro ⟨⟨u,v⟩,_,hh⟩
      exact ⟨_,_,hh⟩
    · intro hh
      obtain ⟨u,v,hu,hv,hb⟩ := boundedBad b x hh
      rw [words_eq]
      exact ⟨_,List.mem_flatMap.mpr ⟨_,words_complete _ _ _ hu,List.mem_map.mpr
        ⟨_,words_complete _ _ _ hv,rfl⟩⟩,hb⟩
  simp only [valid,Bool.not_eq_true',← Bool.not_eq_true,FlatEmpty.foldOr,
    Bool.false_eq_true,false_or,h,badIff,not_not]

#print axioms valid_prim
#print axioms valid_correct

end FlatRS
