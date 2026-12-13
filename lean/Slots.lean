import Std

/- Half-open intervals, a finite row, and an existential subinterval test. -/
namespace Slots
variable {C : Type}
structure Block where
  l : Nat
  r : Nat
  deriving DecidableEq, Repr

def inside (b : Block) (t : Nat) := b.l ≤ t ∧ t < b.r
def span (b : Block) := b.r - b.l
def shift (d : Nat) (b : Block) : Block := ⟨b.l+d,b.r+d⟩

structure Row (C : Type) where
  width : Nat
  blocks : List Block
  atSlot : Nat → C

def Shape (x : Row C) :=
  (∀ b ∈ x.blocks, b.l < b.r ∧ b.r ≤ x.width) ∧
  x.blocks.Pairwise (fun b d => b.r ≤ d.l)

def Seed (I : C → Prop) (x : Row C) :=
  ∃ b ∈ x.blocks, ∀ t, inside b t → I (x.atSlot t)

def Legal (I : C → Prop) (x : Row C) := Shape x ∧ Seed I x

def Links (R : C → C → Prop) (x y : Row C) :=
  x.width = y.width ∧ ∀ b ∈ x.blocks, ∃ d ∈ y.blocks,
    b.l ≤ d.l ∧ d.r ≤ b.r ∧ span d < span b ∧
    ∀ t, inside d t → R (x.atSlot t) (y.atSlot t)

def Adj (R : C → C → Prop) (x y : Row C) := Links R x y ∨ Links R y x

def Walk (I : C → Prop) (R : C → C → Prop) (n : Nat) :=
  ∃ f : Nat → C, I (f 0) ∧ ∀ i, i < n → R (f i) (f (i+1))

def Clique (I : C → Prop) (R : C → C → Prop) (n : Nat) :=
  ∃ xs : List (Row C), xs.length = n ∧ (∀ x ∈ xs, Legal I x) ∧ xs.Pairwise (Adj R)

def chain {A : Type} (D : A → A → Prop) : List A → Prop
  | [] => True
  | [_] => True
  | a::b::xs => D a b ∧ chain D (b::xs)

theorem pairChain {A : Type} {D : A → A → Prop} {xs : List A}
    (h : xs.Pairwise D) : chain D xs := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    cases xs with
    | nil => trivial
    | cons y ys =>
      rw [List.pairwise_cons] at h
      exact ⟨h.1 y (by simp), ih h.2⟩

theorem extract {I : C → Prop} {R : C → C → Prop}
    {xs : List (Row C)} (hv : ∀ x ∈ xs, Legal I x) (hc : chain (Links R) xs)
    (x : Row C) (b : Block) (hb : b ∈ x.blocks) (hx : Shape x)
    (h : chain (Links R) (x::xs)) :
    ∃ t, inside b t ∧ Walk (fun c => c = x.atSlot t) R xs.length := by
  induction xs generalizing x b with
  | nil =>
    have hlt := (hx.1 b hb).1
    exact ⟨b.l, ⟨Nat.le_refl _, hlt⟩, fun _ => x.atSlot b.l, rfl, by simp⟩
  | cons y ys ih =>
    have hy := (hv y (by simp)).1
    obtain ⟨d,hd,hl,hr,_,hs⟩ := h.1.2 b hb
    obtain ⟨t,ht,f,hf,hw⟩ :=
      ih (fun u hu => hv u (List.mem_cons_of_mem _ hu)) (by
        cases ys with
        | nil => trivial
        | cons _ _ => exact hc.2) y d hd hy hc
    refine ⟨t, ⟨Nat.le_trans hl ht.1, Nat.lt_of_lt_of_le ht.2 hr⟩,
      (fun i => match i with | 0 => x.atSlot t | j+1 => f j), rfl, ?_⟩
    intro i hi
    cases i with
    | zero => change R (x.atSlot t) (f 0); rw [hf]; exact hs t ht
    | succ j => exact hw j (by simp at hi; exact hi)

def low (x : Row C) := x.blocks.foldr (fun b z => min (span b) z) (x.width+1)

theorem low_le {x : Row C} {b : Block} (h : b ∈ x.blocks) : low x ≤ span b := by
  unfold low
  generalize x.blocks = L at *
  induction L with
  | nil => simp at h
  | cons a xs ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hh
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih hh)

theorem lower {x y : Row C} {R : C → C → Prop} {I : C → Prop}
    (hy : Legal I y) (h : Links R x y) : low y < low x := by
  obtain ⟨u,hu,_⟩ := hy.2
  have h0 : low y < x.width+1 := by
    have h1 := low_le hu
    have h2 := (hy.1.1 u hu).2
    unfold span at h1
    have := h.1
    omega
  have hh : ∀ a ∈ x.blocks, low y < span a := by
    intro a ha
    obtain ⟨d,hd,_,_,hv,_⟩ := h.2 a ha
    exact Nat.lt_of_le_of_lt (low_le hd) hv
  unfold low at *
  clear h
  generalize x.blocks = L at hh ⊢
  induction L with
  | nil => exact h0
  | cons a l ih =>
    simp only [List.foldr_cons]
    have h1 := hh a (by simp)
    have h2 := ih (fun b hb => hh b (by simp [hb]))
    omega

theorem ordered {I : C → Prop} {R : C → C → Prop} {xs : List (Row C)}
    (h : xs.Pairwise (Adj R)) (hv : ∀ x ∈ xs, Legal I x) :
    ∃ ys, List.Perm ys xs ∧ ys.Pairwise (Links R) := by
  let le := fun a b : Row C => decide (low b ≤ low a)
  have hp := List.mergeSort_perm xs le
  have hs := List.sorted_mergeSort (le := le)
    (by intro a b c; simp [le]; omega) (by intro a b; simp [le]; omega) xs
  have ha := (hp.pairwise_iff (by intro a b h1; exact Or.symm h1 : ∀ {a b}, Adj R a b → Adj R b a)).mpr h
  refine ⟨_,hp, List.pairwise_iff_getElem.mpr ?_⟩
  intro i j hi hj hij
  have hle := of_decide_eq_true (List.pairwise_iff_getElem.mp hs i j hi hj hij)
  rcases List.pairwise_iff_getElem.mp ha i j hi hj hij with e|e
  · exact e
  · have hlt := lower (hv _ (hp.mem_iff.mp (List.getElem_mem hi))) e
    omega

theorem sound {I : C → Prop} {R : C → C → Prop} {n : Nat}
    (h : Clique I R (n+1)) : Walk I R n := by
  obtain ⟨xs,len,hv,hp⟩ := h
  obtain ⟨ys,perm,ho⟩ := ordered hp hv
  have hy : ∀ x ∈ ys, Legal I x := fun x hx => hv x (perm.mem_iff.mp hx)
  rw [← perm.length_eq] at len
  cases ys with
  | nil => simp at len
  | cons x l =>
    obtain ⟨hs,b,hb,hi⟩ := hy x (by simp)
    obtain ⟨t,ht,f,hf,hw⟩ := extract (xs:=l)
      (fun y h => hy y (List.mem_cons_of_mem _ h))
      (pairChain (List.pairwise_cons.mp ho).2) x b hb hs (pairChain ho)
    simp at len
    subst n
    exact ⟨f, hf.symm ▸ hi t ht, hw⟩

def fork (w : Nat) (x y : Row C) : Row C :=
  ⟨2*w, x.blocks ++ y.blocks.map (shift w),
    fun t => if t < w then x.atSlot t else y.atSlot (t-w)⟩

def root (w : Nat) (c : C) : Row C := ⟨2*w, [⟨w,2*w⟩], fun _ => c⟩

def rows (f : Nat → C) : Nat → Nat → Row C
  | 0, _ => ⟨1,[],f⟩
  | n+1, 0 => root (2^n) (f 0)
  | n+1, i+1 => fork (2^n) (rows f n i) (rows (fun j => f (j+1)) n i)

def Good (w : Nat) (c : C) (x : Row C) :=
  x.width = w ∧ Shape x ∧ Seed (fun v => v = c) x ∧
  ∀ b ∈ x.blocks, span b < w

theorem goodFork {x y : Row C} {w : Nat} {a b : C}
    (hx : Good w a x) (hy : Good w b y) : Good (2*w) a (fork w x y) := by
  have wx := hx.1
  have wy := hy.1
  refine ⟨rfl,⟨?_,?_⟩,?_,?_⟩
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · have := hx.2.1.1 d hd
      change d.l < d.r ∧ d.r ≤ 2*w
      omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      have := hy.2.1.1 u hu
      simp only [shift,fork]
      omega
  · apply List.pairwise_append.mpr
    refine ⟨hx.2.1.2, hy.2.1.2.map (shift w) (fun u v h => Nat.add_le_add_right h w), ?_⟩
    intro u hu v hv
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
    have := hx.2.1.1 u hu
    simp only [shift]
    omega
  · obtain ⟨u,hu,ha⟩ := hx.2.2.1
    refine ⟨u,List.mem_append_left _ hu,?_⟩
    intro t ht
    have hr := (hx.2.1.1 u hu).2
    have lt : t < w := by unfold inside at ht; omega
    simpa [fork,lt] using ha t ht
  · intro d hd
    rcases List.mem_append.mp hd with hd | hd
    · have := hx.2.2.2 d hd
      omega
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
      have := hy.2.2.2 u hu
      simp only [shift,span] at *
      omega

theorem good (f : Nat → C) (n i : Nat) (hi : i < n) :
    Good (2^n) (f 0) (rows f n i) := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm]
    cases i with
    | zero =>
      have hw : 0 < 2^n := Nat.pow_pos (by decide)
      simp [Good,rows,root,Seed,Shape,span]
      omega
    | succ i =>
      exact goodFork (ih f i (by omega)) (ih (fun j => f (j+1)) i (by omega))

theorem linksFork {x x' y y' : Row C} {R : C → C → Prop} {w : Nat}
    (hs : Shape x) (hw : x.width = w)
    (h : Links R x y) (h' : Links R x' y') :
    Links R (fork w x x') (fork w y y') := by
  refine ⟨rfl,?_⟩
  intro b hb
  rcases List.mem_append.mp hb with h1|h1
  · obtain ⟨d,hd,hl,hr,hlt,ha⟩ := h.2 b h1
    refine ⟨d,List.mem_append_left _ hd,hl,hr,hlt,?_⟩
    intro t ht
    have h2 := hs.1 b h1
    have lt : t < w := by unfold inside at ht; omega
    simpa [fork,lt] using ha t ht
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h1
    obtain ⟨d,hd,hl,hr,hlt,ha⟩ := h'.2 u hu
    refine ⟨shift w d,List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩),
      Nat.add_le_add_right hl _, Nat.add_le_add_right hr _,?_,?_⟩
    · simp only [shift,span] at *; omega
    · intro t ht
      simp only [inside,shift] at ht
      have nt : ¬ t < w := by omega
      simpa [fork,nt] using ha (t-w) (by unfold inside; omega)

theorem linksRoot {x y : Row C} {R : C → C → Prop} {w : Nat} {a b : C}
    (hy : Good w b y) (hr : R a b) :
    Links R (root w a) (fork w x y) := by
  refine ⟨rfl,?_⟩
  intro e he
  simp only [root,List.mem_singleton] at he
  subst e
  obtain ⟨d,hd,ha⟩ := hy.2.2.1
  have h0 := hy.1
  have h1 := hy.2.1.1 d hd
  have h2 := hy.2.2.2 d hd
  refine ⟨shift w d, List.mem_append_right _ (List.mem_map.mpr ⟨d,hd,rfl⟩),?_,?_,?_,?_⟩
  · simp [shift]
  · simp only [shift]; omega
  · simp only [shift,span] at *; omega
  · intro t ht
    simp only [inside,shift] at ht
    have nt : ¬ t < w := by omega
    have eq := ha (t-w) (by unfold inside; omega)
    simpa [root,fork,nt,eq] using hr

theorem allPairs {R : C → C → Prop} (f : Nat → C) (n : Nat)
    (hf : ∀ k, k+1 < n → R (f k) (f (k+1)))
    (i j : Nat) (hij : i < j) (hj : j < n) :
    Links R (rows f n i) (rows f n j) := by
  induction n generalizing i j f with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        exact linksRoot (good (fun k => f (k+1)) n j (by omega)) (hf 0 (by omega))
      | succ i =>
        have hg := good f n i (by omega)
        exact linksFork hg.2.1 hg.1
          (ih f (fun k hk => hf k (by omega)) i j (by omega) (by omega))
          (ih (fun k => f (k+1)) (fun k hk => hf (k+1) (by omega)) i j (by omega) (by omega))

theorem complete {I : C → Prop} {R : C → C → Prop} {n : Nat}
    (h : Walk I R n) : Clique I R (n+1) := by
  obtain ⟨f,hi,hf⟩ := h
  refine ⟨(List.range (n+1)).map (rows f (n+1)), by simp, ?_, ?_⟩
  · intro x hx
    obtain ⟨i,hm,rfl⟩ := List.mem_map.mp hx
    have g := good f (n+1) i (List.mem_range.mp hm)
    obtain ⟨b,hb,hs⟩ := g.2.2.1
    exact ⟨g.2.1,b,hb,fun t ht => (hs t ht).symm ▸ hi⟩
  · rw [List.pairwise_map, List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    exact Or.inl (allPairs f (n+1) (fun k hk => hf k (by omega)) i j hij (by simpa using hj))

theorem equivalence (I : C → Prop) (R : C → C → Prop) (n : Nat) :
    Clique I R (n+1) ↔ Walk I R n := ⟨sound,complete⟩

#print axioms equivalence
end Slots
