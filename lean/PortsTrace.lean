import FixedBlocks

/-! C2-34: a deterministic synchronous language as a strictly 2-local
language of names. It suffices to store the entering state: the exiting
state is already determined by the letter. Empty words are excluded. -/
namespace PortsTrace
open Machines
variable {A B : Type}

structure LocalRule (A : Type) where
  first : A → Bool
  last : A → Bool
  next : A → A → Bool

def tail (t : LocalRule A) (a : A) : List A → Prop
  | [] => t.last a = true
  | b::bs => t.next a b = true ∧ tail t b bs

def localWord (t : LocalRule A) : List A → Prop
  | [] => False
  | a::as => t.first a = true ∧ tail t a as

def update (t : LocalRule A) (s : Option (Option A)) (x : A) : Option (Option A) :=
  s.bind (fun prev => if prev.elim (t.first x) (fun y => t.next y x) then some (some x) else none)

def result (t : LocalRule A) (s : Option (Option A)) :=
  s.elim false (fun r => r.elim false t.last)

def machine (a : Table A) (t : LocalRule A) : DFA A :=
  ⟨_,FixedBlocks.optional (FixedBlocks.optional a),some none, update t, result t⟩

theorem dead (t : LocalRule A) (xs : List A) : xs.foldl (update t) none = none := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem validTail (t : LocalRule A) (x : A) (xs : List A) :
    result t (xs.foldl (update t) (some (some x))) = true ↔ tail t x xs := by
  induction xs generalizing x with
  | nil => exact Iff.rfl
  | cons y ys ih =>
    rw [List.foldl_cons,tail]
    change result t (ys.foldl (update t) (if t.next x y then some (some y) else none)) = true ↔ _
    cases t.next x y <;> simp [dead,ih]
    rfl

theorem machine_spec (a : Table A) (t : LocalRule A) (xs : List A) :
    acc (machine a t) xs ↔ localWord t xs := by
  cases xs with
  | nil => exact ⟨fun h => Bool.noConfusion h,False.elim⟩
  | cons x xs =>
    change result t (xs.foldl (update t) (if t.first x then some (some x) else none)) = true ↔ _
    rw [localWord]
    cases t.first x <;> simp [dead,validTail]
    rfl

abbrev Mark (d : DFA A) := d.S × A

def alphabet (a : Table A) (d : DFA A) : Table (Mark d) := prod d.tab a

def rule (d : DFA A) : LocalRule (Mark d) := by
  letI := d.tab.eq
  exact ⟨fun x => decide (x.1=d.init), fun x => d.out (d.step x.1 x.2),
    fun x y => decide (y.1=d.step x.1 x.2)⟩

def trace (d : DFA A) (q : d.S) : List A → List (Mark d)
  | [] => []
  | x::xs => (q,x)::trace d (d.step q x) xs

theorem erase (d : DFA A) (q : d.S) (xs : List A) :
    (trace d q xs).map Prod.snd = xs := by
  induction xs generalizing q <;> simp [trace, *]

theorem tail_spec (d : DFA A) (a : Mark d) (l : List (Mark d)) :
    tail (rule d) a l ↔
      l = trace d (d.step a.1 a.2) (l.map Prod.snd) ∧
      d.out ((l.map Prod.snd).foldl d.step (d.step a.1 a.2)) = true := by
  induction l generalizing a with
  | nil => simp [tail,rule,trace]
  | cons b l ih =>
    rw [tail,ih]
    simp only [rule,decide_eq_true_eq,List.map_cons,trace,List.cons.injEq,Prod.ext_iff,
      and_true,List.foldl_cons]
    constructor
    · rintro ⟨he,hf,hg⟩
      rw [← he]
      exact ⟨⟨rfl,hf⟩,hg⟩
    · rintro ⟨⟨he,hf⟩,hg⟩
      rw [← he] at hf hg
      exact ⟨he,hf,hg⟩

theorem local_spec (d : DFA A) (l : List (Mark d)) :
    localWord (rule d) l ↔
      l ≠ [] ∧ l = trace d d.init (l.map Prod.snd) ∧ acc d (l.map Prod.snd) := by
  cases l with
  | nil => simp [localWord]
  | cons a l =>
    rw [localWord,tail_spec]
    simp only [rule,decide_eq_true_eq,List.map_cons,trace,List.cons.injEq,Prod.ext_iff,
      and_true,acc,List.foldl_cons,ne_eq,List.cons_ne_nil,not_false_eq_true,true_and]
    constructor
    · rintro ⟨he,hf,hg⟩
      rw [he] at hf hg
      exact ⟨⟨he,hf⟩,hg⟩
    · rintro ⟨⟨he,hf⟩,hg⟩
      rw [he]
      exact ⟨rfl,hf,hg⟩

theorem unique (d : DFA A) (xs : List A) (hx : xs ≠ []) (ha : acc d xs) :
    ∃ l : List (Mark d), localWord (rule d) l ∧ l.map Prod.snd = xs ∧
      ∀ t, localWord (rule d) t → t.map Prod.snd = xs → t = l := by
  refine ⟨trace d d.init xs,(local_spec d _).mpr ?_,erase d _ _,?_⟩
  · rw [erase]
    refine ⟨?_,rfl,ha⟩
    intro h
    exact hx ((erase d d.init xs).symm.trans (congrArg (List.map Prod.snd) h))
  · intro t ht he
    rw [← he]
    exact ((local_spec d t).mp ht).2.1

def src (d : DFA (B × B)) (x : Mark d) : B := x.2.1
def dst (d : DFA (B × B)) (x : Mark d) : B := x.2.2

theorem reconstruct (d : DFA (B × B)) (l : List (Mark d)) :
    (l.map (src d)).zip (l.map (dst d)) = l.map Prod.snd := by
  induction l <;> simp [*,src,dst]

theorem source_injective (d : DFA (B × B))
    (h : ∀ x y z, FixedBlocks.sameLengthEdge d x y → FixedBlocks.sameLengthEdge d x z → y = z)
    {l t : List (Mark d)} (hl : localWord (rule d) l) (ht : localWord (rule d) t)
    (hs : l.map (src d) = t.map (src d)) : l = t := by
  have e (u : List (Mark d)) (hu : localWord (rule d) u) :
      FixedBlocks.sameLengthEdge d (u.map (src d)) (u.map (dst d)) :=
    ⟨by simp,by rw [reconstruct]; exact ((local_spec ..).mp hu).2.2⟩
  have hr := h _ _ _ (e l hl) (hs.symm ▸ (e t ht))
  have he : l.map Prod.snd = t.map Prod.snd := by rw [←reconstruct,←reconstruct,hs,hr]
  exact ((local_spec ..).mp hl).2.1.trans
    ((congrArg (trace d d.init) he).trans ((local_spec ..).mp ht).2.1.symm)

end PortsTrace
