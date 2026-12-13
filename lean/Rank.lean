import Slots
import Finite
namespace Slots
variable {C : Type} {I : C → Prop} {R : C → C → Prop}

-- FO predecessor expressions. Each step uses one existential quantifier.
def level (I : C → Prop) (R : C → C → Prop) : Nat → Row C → Prop
  | 0, x => Legal I x
  | n+1, x => Legal I x ∧ ∃ y, level I R n y ∧ Links R y x

theorem level_path {n : Nat} {x : Row C} (h : level I R n x) :
    ∃ xs : List (Row C), xs.length=n ∧ (∀ y ∈ x::xs, Legal I y) ∧
      chain (Links R) (xs.reverse ++ [x]) := by
  induction n generalizing x with
  | zero => exact ⟨[],rfl, by simpa using (show Legal I x from h), trivial⟩
  | succ n ih =>
    obtain ⟨hx,y,hy,he⟩ := h
    obtain ⟨l,le,hv,hc⟩ := ih hy
    refine ⟨y::l,by simp [le],?_,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hm
      · exact hx
      · exact hv z hm
    · rw [List.reverse_cons,List.append_assoc,List.singleton_append]
      suffices ∀ k : List (Row C), chain (Links R) (k++[y]) →
          chain (Links R) (k++[y,x]) from this _ hc
      intro k
      induction k with
      | nil => exact fun _ => ⟨he,trivial⟩
      | cons z k hi =>
        intro h
        cases k with
        | nil => exact ⟨h.1,he,trivial⟩
        | cons _ _ => exact ⟨h.1,hi h.2⟩

theorem chain_walk {n : Nat} {l : List (Row C)}
    (hl : l.length=n+1) (hv : ∀ y ∈ l, Legal I y) (hc : chain (Links R) l) :
    Walk I R n := by
  cases l with
  | nil => simp at hl
  | cons x l =>
    have ht : chain (Links R) l := by
      cases l with
      | nil => trivial
      | cons _ _ => exact hc.2
    obtain ⟨hs,b,hb,hi⟩ := hv x (by simp)
    obtain ⟨t,ht',f,hf,hw⟩ := extract (fun z h => hv z (List.mem_cons_of_mem _ h))
      ht x b hb hs hc
    simp at hl; subst n
    exact ⟨f,hf.symm ▸ hi t ht',hw⟩

theorem level_walk {n : Nat} {x : Row C} (h : level I R n x) : Walk I R n := by
  obtain ⟨l,hl,hv,hc⟩ := level_path h
  apply chain_walk _ _ hc
  · simp [hl]
  · intro z hz
    apply hv
    simp at hz ⊢
    exact Or.symm hz

def stratum (I : C → Prop) (R : C → C → Prop) (k : Nat) (x : Row C) :=
  level I R k x ∧ ¬level I R (k+1) x

theorem lowerLevel {n : Nat} {x : Row C} (h : level I R (n+1) x) : level I R n x := by
  induction n generalizing x with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨hx,y,hy,e⟩ := h
    exact ⟨hx,y,ih hy,e⟩

theorem leLevel {k m : Nat} {x : Row C} (h : level I R m x)
    (hkm : k ≤ m) : level I R k x := by
  induction m with
  | zero => have : k = 0 := by omega
            subst k; exact h
  | succ m ih =>
    by_cases he : k=m+1
    · subst k; exact h
    · exact ih (lowerLevel h) (by omega)

theorem shapeLevel {k : Nat} {x : Row C} (h : level I R k x) : Legal I x :=
  leLevel (k:=0) h (Nat.zero_le _)

theorem firstGap {n : Nat} {x : Row C} (hx : Legal I x) (hn : ¬level I R n x) :
    ∃ k, k<n ∧ stratum I R k x := by
  induction n with
  | zero => exact False.elim (hn hx)
  | succ n ih =>
    by_cases h : level I R n x
    · exact ⟨n,by omega,h,hn⟩
    · obtain ⟨k,lt,hs⟩ := ih h
      exact ⟨k,by omega,hs⟩

theorem partition {n : Nat} (hn : ¬Walk I R n) {x : Row C} (hx : Legal I x) :
    ∃ k, k<n ∧ stratum I R k x ∧ ∀ j, stratum I R j x → j=k := by
  obtain ⟨k,lt,hs⟩ := firstGap (R:=R) (n:=n) hx (fun h => hn (level_walk h))
  refine ⟨k,lt,hs,?_⟩
  intro j hj
  rcases Nat.lt_trichotomy j k with a|a|a
  · exact False.elim (hj.2 (leLevel hs.1 a))
  · exact a
  · exact False.elim (hs.2 (leLevel hj.1 a))

theorem independent {x y : Row C} {k : Nat} (hx : stratum I R k x)
    (hy : stratum I R k y) (e : Adj R x y) : False := by
  rcases e with h|h
  · exact hy.2 ⟨shapeLevel hy.1,x,hx.1,h⟩
  · exact hx.2 ⟨shapeLevel hx.1,y,hy.1,h⟩

def Colored (I : C → Prop) (R : C → C → Prop) (n : Nat) :=
  ∃ f : Row C → Nat, (∀ x, Legal I x → f x < n) ∧
    ∀ x y, Legal I x → Legal I y → Adj R x y → f x ≠ f y

theorem exactColors (I : C → Prop) (R : C → C → Prop) (n : Nat) :
    Colored I R n ↔ ¬ Walk I R n := by
  constructor
  · rintro ⟨f,hf,he⟩ hw
    obtain ⟨l,hl,hv,hp⟩ := complete hw
    have hd : (l.map f).Nodup := by
      unfold List.Nodup
      rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact he _ _ (hv _ (List.getElem_mem hi)) (hv _ (List.getElem_mem hj))
        (List.pairwise_iff_getElem.mp hp i j hi hj hij)
    have hb := Checks.pigeonBound (p:=List.range n) hd (by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
      exact List.mem_range.mpr (hf _ (hv _ hx)))
    simp [hl] at hb; omega
  · intro hn
    classical
    have can : ∀ x : Row C, ∃ k, Legal I x → k<n ∧ stratum I R k x := by
      intro x
      by_cases hx : Legal I x
      · obtain ⟨k,lt,hs,_⟩ := partition hn hx
        exact ⟨k,fun _ => ⟨lt,hs⟩⟩
      · exact ⟨0,fun he => False.elim (hx he)⟩
    let f := fun x => Classical.choose (can x)
    have goodf : ∀ x, Legal I x → f x < n ∧ stratum I R (f x) x :=
      fun x => Classical.choose_spec (can x)
    refine ⟨f,fun x hx => (goodf x hx).1,?_⟩
    intro x y hx hy e eq
    exact independent (eq ▸ (goodf x hx).2 : stratum I R (f y) x) (goodf y hy).2 e

theorem walk_truncate {k m : Nat} (h : Walk I R m) (le : k ≤ m) : Walk I R k := by
  obtain ⟨f,hi,hf⟩ := h
  exact ⟨f,hi,fun i lt => hf i (Nat.lt_of_lt_of_le lt le)⟩

def Bounded (I : C → Prop) (R : C → C → Prop) :=
  ∃ k, ∀ n, Clique I R n → n ≤ k

theorem threshold (I : C → Prop) (R : C → C → Prop) (k : Nat) :
    (∀ n, Clique I R n → n ≤ k) ↔ ¬ Walk I R k := by
  constructor
  · intro h w
    have := h _ (complete w)
    omega
  · intro h n hn
    cases n with
    | zero => omega
    | succ n =>
      by_cases lt : k ≤ n
      · exact False.elim (h (walk_truncate (sound hn) lt))
      · omega

theorem bounded_iff (I : C → Prop) (R : C → C → Prop) :
    Bounded I R ↔ ∃ k, ¬Walk I R k := exists_congr (threshold I R)
#print axioms exactColors
#print axioms bounded_iff
#print axioms partition
end Slots
