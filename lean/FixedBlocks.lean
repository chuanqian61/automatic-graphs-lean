import Automata
import Finite

namespace FixedBlocks
open Machines

structure Code (A B : Type) where
  width : Nat
  pos : 0 < width
  block : A → List B
  length_block : ∀ a, (block a).length = width
  injective : ∀ a b, block a = block b → a = b

variable {A B : Type}

def encode (c : Code A B) (l : List A) : List B := l.flatMap c.block

theorem encode_length (c : Code A B) (l : List A) :
    (encode c l).length = l.length*c.width := by
  induction l with
  | nil => simp [encode]
  | cons a l ih =>
    change (c.block a ++ encode c l).length = (l.length+1)*c.width
    simp [List.length_append,c.length_block,ih,Nat.add_mul,Nat.add_comm]

theorem encode_injective (c : Code A B) (x y : List A) :
    encode c x = encode c y → x = y := by
  intro h
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b y =>
      have hh := congrArg List.length h
      simp [encode,List.flatMap_cons,c.length_block] at hh
      have hp := c.pos
      omega
  | cons a x ih =>
    cases y with
    | nil =>
      have hh := congrArg List.length h
      simp [encode,List.flatMap_cons,c.length_block] at hh
      have hp := c.pos
      omega
    | cons b y =>
      change c.block a ++ encode c x = c.block b ++ encode c y at h
      have hb := congrArg (List.take c.width) h
      rw [← c.length_block a, List.take_left, c.length_block a,
        ← c.length_block b, List.take_left] at hb
      have e := c.injective _ _ hb
      subst b
      exact congrArg (List.cons a) (ih y (List.append_cancel_left h))

def decode [DecidableEq B] (c : Code A B) (a : Table A) (v : List B) : Option A :=
  a.values.find? (fun s => decide (c.block s = v))

theorem decode_ok [DecidableEq B] (c : Code A B) (a : Table A) (v : List B) (s : A) :
    decode c a v = some s ↔ c.block s = v := by
  constructor
  · intro h
    exact of_decide_eq_true (List.find?_some (p := fun t => decide (c.block t = v)) h)
  · intro h
    have ht : (decode c a v).isSome := List.find?_isSome.mpr ⟨s,a.all s,decide_eq_true h⟩
    generalize hx : decode c a v = x at ht
    cases x with
    | none => simp at ht
    | some t =>
      have he : c.block t = v := of_decide_eq_true (List.find?_some (p := fun t => decide (c.block t = v)) hx)
      rw [c.injective t s (he.trans h.symm)]

def pairCode (c : Code A B) : Code (A × A) (B × B) where
  width := c.width
  pos := c.pos
  block x := (c.block x.1).zip (c.block x.2)
  length_block x := by simp [c.length_block]
  injective x y h := by
    have h1 := congrArg (List.map Prod.fst) h
    have h2 := congrArg (List.map Prod.snd) h
    rw [List.map_fst_zip (by simp [c.length_block]), List.map_fst_zip (by simp [c.length_block])] at h1
    rw [List.map_snd_zip (by simp [c.length_block]), List.map_snd_zip (by simp [c.length_block])] at h2
    exact Prod.ext (c.injective _ _ h1) (c.injective _ _ h2)

theorem zip_encode (c : Code A B) (x y : List A) (h : x.length = y.length) :
    (encode c x).zip (encode c y) = encode (pairCode c) (x.zip y) := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons b l => simp at h
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y =>
      change (c.block a ++ encode c x).zip (c.block b ++ encode c y) =
        (c.block a).zip (c.block b) ++ encode (pairCode c) (x.zip y)
      rw [List.zip_append (by simp [c.length_block]),ih _ (by simpa using h)]

end FixedBlocks

namespace FixedBlocks
open Machines
variable {A B : Type}

def short (a : Table B) (n : Nat) : Table {l : List B // l.length < n} := by
  let _ := a.eq
  let candidates := (List.range n).flatMap (Checks.vectors a.values)
  let values : List {l : List B // l.length < n} := candidates.filterMap (fun l => if h : l.length < n then some ⟨l,h⟩ else none)
  refine ⟨values, ?_, inferInstance⟩
  intro l
  have h : l.val ∈ candidates := by
    apply List.mem_flatMap.mpr
    exact ⟨l.val.length,List.mem_range.mpr l.property, by
      simpa using Checks.vec_mem (l:=l.val) id (fun x => a.all x)⟩
  exact List.mem_filterMap.mpr ⟨l.val,h,by simp [l.property]⟩

def optional (a : Table A) : Table (Option A) := by
  let _ := a.eq
  refine ⟨none :: a.values.map some,?_,inferInstance⟩
  intro x
  cases x with
  | none => simp
  | some x => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (a.all x))

def Buffer (B : Type) (n : Nat) := {l : List B // l.length < n}
def FState (q B : Type) (n : Nat) := Option (q × Buffer B n)

def reset (c : Code A B) : Buffer B c.width := ⟨[], c.pos⟩

def feed [DecidableEq B] (a : Table A) (c : Code A B) (qstep : Q → A → Q)
    (s : FState Q B c.width) (b : B) : FState Q B c.width :=
  match s with
  | none => none
  | some (q,r) =>
    let t := r.val ++ [b]
    if h : t.length < c.width then some (q,⟨t,h⟩)
    else (decode c a t).map (fun x => (qstep q x,reset c))

def compiled (a : Table A) (b : Table B) (c : Code A B) (d : DFA A) : DFA B :=
  let _ := b.eq
  ⟨FState d.S B c.width, optional (prod d.tab (short b c.width)), some (d.init,reset c),
    feed a c d.step,
    fun s => match s with
      | none => false
      | some (q,r) => r.val.isEmpty && d.out q⟩

theorem run_chunk [DecidableEq B] (a : Table A) (c : Code A B) (f : Q → A → Q)
    (q : Q) (s : Buffer B c.width) (ys : List B) (x : A)
    (h : s.val ++ ys = c.block x) :
    ys.foldl (feed a c f) (some (q,s)) = some (f q x,reset c) := by
  induction ys generalizing s with
  | nil =>
    have he := congrArg List.length h
    simp [c.length_block] at he
    have hh := s.property
    omega
  | cons b ys ih =>
    have he := congrArg List.length h
    simp [c.length_block] at he
    change ys.foldl (feed a c f) (feed a c f (some (q,s)) b) = _
    cases ys with
    | nil =>
      simp only [List.length_nil] at he
      have k : ¬s.val.length + 1 < c.width := by omega
      have dd : decode c a (s.val ++ [b]) = some x := (decode_ok ..).2 h.symm
      simp [feed,k,dd]
    | cons b' ys =>
      simp only [List.length_cons] at he
      have k : (s.val ++ [b]).length < c.width := by simp; omega
      have hh : (s.val ++ [b]) ++ (b' :: ys) = c.block x := by simpa [List.append_assoc] using h
      simpa only [feed,dif_pos k] using ih ⟨s.val ++ [b],k⟩ hh

theorem run_encoding [DecidableEq B] (a : Table A) (c : Code A B) (f : Q → A → Q)
    (q : Q) (x : List A) :
    (encode c x).foldl (feed a c f) (some (q,reset c)) =
      some (x.foldl f q,reset c) := by
  induction x generalizing q with
  | nil => rfl
  | cons y x ih =>
    change (c.block y ++ encode c x).foldl (feed a c f) (some (q,reset c)) = _
    rw [List.foldl_append,run_chunk a c f q (reset c) (c.block y) y (by rfl)]
    exact ih (f q y)

theorem snocInduction {T : Type} {P : List T → Prop} (l : List T)
    (nil : P []) (snoc : ∀ xs b, P xs → P (xs ++ [b])) : P l := by
  have hr : ∀ t : List T, P t.reverse := by
    intro t
    induction t with
    | nil => exact nil
    | cons b t ih => simpa only [List.reverse_cons] using snoc t.reverse b ih
  simpa only [List.reverse_reverse] using hr l.reverse

theorem live_prefix [DecidableEq B] (a : Table A) (c : Code A B) (f : Q → A → Q)
    (init : Q) (xs : List B) (q : Q) (s : Buffer B c.width)
    (run : xs.foldl (feed a c f) (some (init,reset c)) = some (q,s)) :
    ∃ w : List A, xs = encode c w ++ s.val ∧ w.foldl f init = q := by
  induction xs using snocInduction generalizing q s with
  | nil =>
    have he : (init,reset c) = (q,s) := Option.some.inj run
    have ss : reset c = s := congrArg Prod.snd he
    exact ⟨[],by rw [←ss]; rfl,congrArg Prod.fst he⟩
  | snoc xs b ih =>
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at run
    generalize he : xs.foldl (feed a c f) (some (init,reset c)) = st at run
    cases st with
    | none => simp [feed] at run
    | some old =>
      obtain ⟨p,r⟩ := old
      obtain ⟨w,hw,hs⟩ := ih p r he
      by_cases k : (r.val ++ [b]).length < c.width
      · simp only [feed,dif_pos k,Option.some.injEq,Prod.mk.injEq] at run
        have ht := Option.some.inj run
        refine ⟨w,?_,hs.trans (congrArg Prod.fst ht)⟩
        have ss : (⟨r.val ++ [b],k⟩ : Buffer B c.width) = s := congrArg Prod.snd ht
        rw [← ss, hw, List.append_assoc]
      · simp only [feed,dif_neg k] at run
        generalize hd : decode c a (r.val ++ [b]) = t at run
        cases t with
        | none => simp at run
        | some x =>
          have he : (f p x,reset c) = (q,s) := Option.some.inj run
          have hx := (decode_ok c a _ x).1 hd
          refine ⟨w ++ [x],?_,?_⟩
          · have ss : reset c = s := congrArg Prod.snd he
            rw [←ss, hw,List.append_assoc,← hx]
            simp [encode,reset]
          · rw [List.foldl_append,hs]
            exact congrArg Prod.fst he

theorem compiler_correct (a : Table A) (b : Table B) (c : Code A B) (d : DFA A)
    (xs : List B) : acc (compiled a b c d) xs ↔ ∃ w, xs = encode c w ∧ acc d w := by
  let _ := b.eq
  change (match xs.foldl (feed a c d.step) (some (d.init,reset c)) with
     | none => false
     | some (q,s) => s.val.isEmpty && d.out q) = true ↔ _
  constructor
  · intro hh
    generalize h : xs.foldl (feed a c d.step) (some (d.init,reset c)) = o at hh
    cases o with
    | none => simp at hh
    | some qs =>
      obtain ⟨q,s⟩ := qs
      simp only [Bool.and_eq_true,List.isEmpty_iff] at hh
      obtain ⟨w,hx,hq⟩ := live_prefix a c d.step d.init xs q s h
      exact ⟨w, by simpa [hh.1] using hx, by simpa only [acc,hq] using hh.2⟩
  · rintro ⟨w,rfl,hw⟩
    rw [run_encoding]
    exact hw

end FixedBlocks

namespace FixedBlocks
open Machines
variable {A B : Type}

def binaryAlphabet : Table Bool := ⟨[false,true],by intro b; cases b <;> simp,inferInstance⟩

def binaryCode (a : Table A) : Code A Bool := by
  let _ := a.eq
  refine ⟨1+a.values.length,by omega,
    (fun x => false :: a.values.map (fun y => decide (y = x))),?_,?_⟩
  · intro a
    simp [Nat.add_comm]
  · intro x y h
    have hm := List.cons.inj h
    have e := List.map_inj_left.mp hm.2 x (a.all x)
    simpa using e.symm

theorem compiled_on_encoding (a : Table A) (b : Table B) (c : Code A B)
    (d : DFA A) (x : List A) :
    acc (compiled a b c d) (encode c x) ↔ acc d x := by
  rw [compiler_correct]
  constructor
  · rintro ⟨w,he,hw⟩
    rw [encode_injective c x w he]
    exact hw
  · intro h
    exact ⟨x,rfl,h⟩

def sameLengthEdge (d : DFA (A × A)) (x y : List A) :=
  x.length = y.length ∧ acc d (x.zip y)

theorem compiled_same_length_edge (a : Table A) (b : Table B) (c : Code A B)
    (d : DFA (A × A)) (x y : List A) :
    sameLengthEdge (compiled (prod a a) (prod b b) (pairCode c) d) (encode c x) (encode c y) ↔
    sameLengthEdge d x y := by
  unfold sameLengthEdge
  have hlen : (encode c x).length = (encode c y).length ↔ x.length = y.length := by
    rw [encode_length,encode_length]
    exact ⟨Nat.eq_of_mul_eq_mul_right c.pos, fun h => by rw [h]⟩
  constructor
  · rintro ⟨he,hb⟩
    have e := hlen.mp he
    rw [zip_encode c x y e] at hb
    exact ⟨e,(compiled_on_encoding ..).mp hb⟩
  · rintro ⟨e,h⟩
    refine ⟨hlen.mpr e,?_⟩
    rw [zip_encode c x y e]
    exact (compiled_on_encoding ..).mpr h

theorem binary_vertex_image (a : Table A) (d : DFA A) (s : List Bool) :
    acc (compiled a binaryAlphabet (binaryCode a) d) s ↔
      ∃ v, acc d v ∧ s = encode (binaryCode a) v := by
  rw [compiler_correct]
  simp only [and_comm]

end FixedBlocks

namespace FixedBlocks
open Machines
variable {A B : Type}

def GraphIso (V W : Type) (E : V → V → Prop) (F : W → W → Prop)
    (g : V → W) : Prop :=
  (∀ u v, g u = g v → u = v) ∧ (∀ x, ∃ u, g u = x) ∧
  ∀ u v, E u v ↔ F (g u) (g v)

def binaryD (a : Table A) (d : DFA A) := compiled a binaryAlphabet (binaryCode a) d
def binaryE (a : Table A) (d : DFA (A × A)) :=
  compiled (prod a a) (prod binaryAlphabet binaryAlphabet) (pairCode (binaryCode a)) d

def binaryVertex (a : Table A) (v : DFA A) :
    {x // acc v x} → {x // acc (binaryD a v) x} :=
  fun x => ⟨encode (binaryCode a) x.val, (compiled_on_encoding ..).mpr x.property⟩

theorem binary_isomorphism (a : Table A) (v : DFA A) (e : DFA (A × A)) :
    GraphIso _ _
      (fun x y : {x // acc v x} => sameLengthEdge e x.val y.val)
      (fun x y : {x // acc (binaryD a v) x} => sameLengthEdge (binaryE a e) x.val y.val)
      (binaryVertex a v) := by
  refine ⟨?_,?_,?_⟩
  · intro x y h
    exact Subtype.ext (encode_injective _ _ _ (congrArg Subtype.val h))
  · intro x
    obtain ⟨y,hy,he⟩ := (binary_vertex_image a v x.val).mp x.property
    exact ⟨⟨y,hy⟩,Subtype.ext he.symm⟩
  · intro x y
    exact (compiled_same_length_edge ..).symm

theorem binary_walk_and_clique_image (a : Table A) (e : DFA (A × A)) (xs : List (List A)) :
    (List.Pairwise (fun x y => x ≠ y ∧ sameLengthEdge (binaryE a e) x y)
      (xs.map (encode (binaryCode a))) ↔ List.Pairwise (fun x y => x ≠ y ∧ sameLengthEdge e x y) xs) ∧
    (Slots.chain (sameLengthEdge (binaryE a e)) (xs.map (encode (binaryCode a))) ↔
      Slots.chain (sameLengthEdge e) xs) := by
  have adj (x y : List A) : sameLengthEdge (binaryE a e) (encode (binaryCode a) x) (encode (binaryCode a) y) ↔ sameLengthEdge e x y :=
    compiled_same_length_edge ..
  have neq (x y : List A) : encode (binaryCode a) x ≠ encode (binaryCode a) y ↔ x ≠ y :=
    ⟨fun h he => h (congrArg _ he),fun h he => h (encode_injective _ _ _ he)⟩
  constructor
  · rw [List.pairwise_map]
    constructor <;> intro h <;> apply h.imp <;> intro x y hxy
    · exact ⟨(neq _ _).mp hxy.1,(adj _ _).mp hxy.2⟩
    · exact ⟨(neq _ _).mpr hxy.1,(adj _ _).mpr hxy.2⟩
  · induction xs with
    | nil => simp [Slots.chain]
    | cons x xs ih =>
      cases xs with
      | nil => simp [Slots.chain]
      | cons y ys =>
        change (sameLengthEdge (binaryE a e) (encode (binaryCode a) x) (encode (binaryCode a) y) ∧
          Slots.chain (sameLengthEdge (binaryE a e)) ((y::ys).map (encode (binaryCode a)))) ↔
            (sameLengthEdge e x y ∧ Slots.chain (sameLengthEdge e) (y::ys))
        exact and_congr (adj ..) ih

end FixedBlocks

namespace FixedBlocks
open Machines
variable {A B : Type}

def pull (c : Code A B) (d : DFA B) : DFA A :=
  ⟨d.S,d.tab,d.init,(fun s a => (c.block a).foldl d.step s),d.out⟩

theorem pull_correct (c : Code A B) (d : DFA B) (x : List A) :
    acc (pull c d) x ↔ acc d (encode c x) := by
  have hh : ∀ q : d.S, x.foldl (fun s a => (c.block a).foldl d.step s) q =
        (encode c x).foldl d.step q := by
    induction x with
    | nil => intro q; rfl
    | cons x xs ih =>
      intro q
      change xs.foldl _ ((c.block x).foldl d.step q) =
        (c.block x ++ encode c xs).foldl d.step q
      rw [List.foldl_append]
      exact ih _
  simp only [acc,pull,hh]

def decodeWord (a : Table A) (b : Table B) (c : Code A B) (xs : List B) : Option (List A) :=
  let _ := b.eq
  match xs.foldl (feed a c (fun t a => t ++ [a])) (some ([],reset c)) with
  | none => none
  | some (w,s) => if s.val.isEmpty then some w else none

theorem decodeWord_correct (a : Table A) (b : Table B) (c : Code A B) (xs : List B)
    (v : List A) : decodeWord a b c xs = some v ↔ xs = encode c v := by
  let _ := b.eq
  have accum (l xs : List A) :
      l.foldl (fun t a => t ++ [a]) xs = xs ++ l := by
    induction l generalizing xs with
    | nil => simp
    | cons a l ih => simp [ih,List.append_assoc]
  change ((match xs.foldl (feed a c (fun t a => t ++ [a])) (some ([],reset c)) with
    | none => none
    | some (w,s) => if s.val.isEmpty then some w else none) = some v) ↔ _
  constructor
  · intro h
    generalize hs : xs.foldl (feed a c (fun t a => t ++ [a])) (some ([],reset c)) = y at h
    cases y with
    | none => contradiction
    | some t =>
      obtain ⟨w,s⟩ := t
      by_cases hh : s.val.isEmpty
      · simp [hh] at h
        obtain ⟨l,hl,he⟩ := live_prefix a c (fun t a => t ++ [a]) [] xs w s hs
        rw [accum,List.nil_append] at he
        simpa [List.isEmpty_iff.mp hh,he,h] using hl
      · simp [hh] at h
  · rintro rfl
    rw [run_encoding,accum]
    rfl

def RegularFamily (v : DFA A) (e : DFA (A × A)) (n : Nat) : Prop :=
  ∃ colors : Nat → DFA A,
  (∀ x, acc v x → ∃ i, i < n ∧ acc (colors i) x) ∧
  (∀ i, i < n → ∀ x y, acc v x → acc v y → acc (colors i) x → acc (colors i) y → ¬sameLengthEdge e x y)

theorem binary_regular_family (a : Table A) (v : DFA A) (e : DFA (A × A)) (n : Nat) :
    RegularFamily (binaryD a v) (binaryE a e) n ↔ RegularFamily v e n := by
  constructor
  · rintro ⟨c,hcover,hind⟩
    refine ⟨fun i => pull (binaryCode a) (c i),?_,?_⟩
    · intro x hx
      obtain ⟨i,hi,h⟩ := hcover _ ((compiled_on_encoding ..).mpr hx)
      exact ⟨i,hi,(pull_correct ..).mpr h⟩
    · intro i hi x y hx hy hcx hcy he
      exact hind i hi _ _ ((compiled_on_encoding ..).mpr hx) ((compiled_on_encoding ..).mpr hy)
        ((pull_correct ..).mp hcx) ((pull_correct ..).mp hcy) ((compiled_same_length_edge ..).mpr he)
  · rintro ⟨c,hcover,hind⟩
    refine ⟨fun i => binaryD a (c i),?_,?_⟩
    · intro x hx
      obtain ⟨y,hy,rfl⟩ := (binary_vertex_image a v x).mp hx
      obtain ⟨i,hi,h⟩ := hcover _ hy
      exact ⟨i,hi,(compiled_on_encoding ..).mpr h⟩
    · intro i hi x y hx hy hcx hcy he
      obtain ⟨x',hx',rfl⟩ := (binary_vertex_image a v x).mp hx
      obtain ⟨y',hy',rfl⟩ := (binary_vertex_image a v y).mp hy
      exact hind i hi x' y' hx' hy' ((compiled_on_encoding ..).mp hcx) ((compiled_on_encoding ..).mp hcy)
        ((compiled_same_length_edge ..).mp he)

end FixedBlocks

namespace FixedBlocks
open Machines
variable {A : Type}

def transportColor (a : Table A) (f : List A → Q) (fallback : Q) (bits : List Bool) : Q :=
    match decodeWord a binaryAlphabet (binaryCode a) bits with
    | some x => f x
    | none => fallback

theorem transportColor_on_vertex (a : Table A) (f : List A → Q) (fallback : Q) (x : List A) :
    transportColor a f fallback (encode (binaryCode a) x) = f x := by
  unfold transportColor
  rw [(decodeWord_correct ..).mpr rfl]

theorem transportColor_correct (a : Table A) (v : DFA A) (e : DFA (A×A))
    (f : List A → Q) (fallback : Q)
    (proper : ∀ x y, acc v x → acc v y → sameLengthEdge e x y → f x ≠ f y) :
    ∀ x y, acc (binaryD a v) x → acc (binaryD a v) y →
      sameLengthEdge (binaryE a e) x y → transportColor a f fallback x ≠ transportColor a f fallback y := by
  intro x y hx hy he
  obtain ⟨x',hx',rfl⟩ := (binary_vertex_image a v x).mp hx
  obtain ⟨y',hy',rfl⟩ := (binary_vertex_image a v y).mp hy
  rw [transportColor_on_vertex,transportColor_on_vertex]
  exact proper x' y' hx' hy' ((compiled_same_length_edge ..).mp he)

end FixedBlocks
