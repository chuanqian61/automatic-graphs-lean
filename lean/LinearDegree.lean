import OutputGrowth
import RawHistory

/- Exact degree for the first, non-merging C2-33 family. Each reservoir
   funds only whole rows; no joint assumption on widths at distinct slots. -/
namespace LinearDegree
open History
variable {C : Type}

structure Rules (C : Type) where
  I : Row C → Prop
  Z : Row C → Prop
  J : Row C → Row C → Prop
  forward : ∀ a b c, J a b → J a c → b = c
  backward : ∀ a b c, J b a → J c a → b = c
  uniqueI : ∀ u v, I u → I v → u.size = v.size → u = v
  uniqueZ : ∀ u v, Z u → Z v → u.size = v.size → u = v
  sizeI : ∀ u, I u → ∃ n : Nat, u.size = 2*n+6
  sizeZ : ∀ u, Z u → ∃ n : Nat, u.size = 2*n+6
  sizeJ : ∀ u v, J u v → u.size = v.size

variable (r : Rules C)

inductive Joint : List (Row C) → List (Row C) → Prop
  | nil : Joint [] []
  | cons {x y xs ys} : r.J y x → Joint xs ys → Joint (x::xs) (y::ys)

theorem right_det {xs ys zs : List (Row C)} (h : Joint r xs ys) (g : Joint r xs zs) : ys = zs := by
  induction h generalizing zs with
  | nil => cases g; rfl
  | cons h _ ih =>
    cases g with
    | cons g t => rw [r.backward _ _ _ h g,ih t]

theorem left_det {xs ys zs : List (Row C)} (h : Joint r xs ys) (g : Joint r zs ys) : xs = zs := by
  induction h generalizing zs with
  | nil => cases g; rfl
  | cons h _ ih =>
    cases g with
    | cons g t => rw [r.forward _ _ _ h g,ih t]

inductive Arc : Word C → Word C → Prop
  | pack (a b : Nat) (u z : Row C) (xs ys : List (Row C)) :
    r.I u → r.Z z → Joint r xs ys →
    Arc ⟨a,u::xs,z.size+b⟩ ⟨a+u.size,ys++[z],b⟩

def adj (x y : Word C) := Arc r x y ∨ Arc r y x

def room (n : Nat) := (n-4)/2
def fee (x : Word C) := room x.post + room x.pre
def spanW (x : Word C) := x.pre + (x.data.map Row.size).sum + x.post
def peak (n : Nat) := (n-10)/2

theorem output_unique {x y z : Word C} (h : Arc r x y) (g : Arc r x z)
    (same : y.post=z.post) : y=z := by
  cases h with
  | pack a b u w xs ys hu hw j =>
    generalize hx : (⟨a,u::xs,w.size+b⟩ : Word C) = x' at g
    cases g with
    | pack c e v q ts us hv hq k =>
      obtain ⟨rfl,he,hs⟩ := Word.mk.inj hx
      obtain ⟨rfl,rfl⟩ := List.cons.inj he
      change b=e at same
      subst e
      have h₁ := r.uniqueZ _ _ hw hq (by omega)
      have h₂ := right_det r j k
      rw [h₁,h₂]

theorem input_unique {x y z : Word C} (h : Arc r y x) (g : Arc r z x)
    (same : y.pre=z.pre) : y=z := by
  cases h with
  | pack a b u w xs ys hu hw j =>
    generalize hx : (⟨a+u.size,ys++[w],b⟩ : Word C) = x' at g
    cases g with
    | pack c e v q ts us hv hq k =>
      obtain ⟨hl,he,rfl⟩ := Word.mk.inj hx
      have hrev := congrArg List.reverse he
      simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,List.singleton_append,
        List.cons.injEq] at hrev
      obtain ⟨rfl,hys⟩ := hrev
      have heq : ys=us := by simpa using congrArg List.reverse hys
      subst us
      change a=c at same
      subst c
      have h₁ := r.uniqueI _ _ hu hv (by omega)
      have h₂ := left_det r j k
      rw [h₁,h₂]

def ticket (x y : Word C) (i : Nat) :=
  (Arc r x y ∧ x.post = (2*i+6)+y.post) ∨
  (∃ j, Arc r y x ∧ x.pre = y.pre+(2*j+6) ∧ i=room x.post+j)

theorem outputs {x y : Word C} (h : adj r x y) :
    ∃ i, ticket r x y i ∧ i < fee x := by
  rcases h with h|h
  · cases h with
    | pack a b u z xs ys hu hz j =>
      obtain ⟨i,hi⟩ := r.sizeZ z hz
      exact ⟨i,Or.inl ⟨Arc.pack _ _ _ _ _ _ hu hz j,by simp [hi]⟩,
        by simp only [fee,room];omega⟩
  · cases h with
    | pack a b u z xs ys hu hz j =>
      obtain ⟨i,hi⟩ := r.sizeI u hu
      exact ⟨room b+i,Or.inr ⟨i,Arc.pack _ _ _ _ _ _ hu hz j,by simp [hi],rfl⟩,
        by simp only [fee,room];omega⟩

theorem ticket_unique {x y z : Word C} {i : Nat} (h : ticket r x y i) (g : ticket r x z i) :
    y=z := by
  rcases h with ⟨h,e⟩ | ⟨j,h,e,hj⟩ <;>
    rcases g with ⟨g,f⟩ | ⟨k,g,f,hk⟩
  · exact output_unique r h g (by omega)
  · unfold room at hk;omega
  · unfold room at hj;omega
  · exact input_unique r h g (by omega)

theorem sum_append (xs ys : List Nat) : (xs++ys).sum = xs.sum + ys.sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.add_assoc]

theorem span_bound {x y : Word C} (h : adj r x y) : fee x ≤ peak (spanW x) := by
  rcases h with h|h
  · cases h with
    | pack a b u z xs ys hu hz j =>
      obtain ⟨i,hi⟩ := r.sizeI u hu
      obtain ⟨k,hk⟩ := r.sizeZ z hz
      simp only [fee,room,peak,spanW,List.map_cons,List.sum_cons];omega
  · cases h with
    | pack a b u z xs ys hu hz j =>
      obtain ⟨i,hi⟩ := r.sizeI u hu
      obtain ⟨k,hk⟩ := r.sizeZ z hz
      simp only [fee,room,peak,spanW,List.map_append,sum_append,List.map_cons,
        List.sum_cons,List.map_nil,List.sum_nil];omega

theorem degree {X : Type} (x : X) (ys : List X) (nd : ys.Nodup)
    (v : X → Word C) (hv : ∀ y ∈ ys, adj r (v x) (v y))
    (hi : ∀ y ∈ ys, ∀ z ∈ ys, v y = v z → y=z) : ys.length ≤ peak (spanW (v x)) := by
  classical
  let f (y : X) := if h : y ∈ ys then Classical.choose (outputs r (hv y h)) else 0
  have hf (y : X) (hy : y ∈ ys) :
      ticket r (v x) (v y) (f y) ∧ f y < fee (v x) := by
    simpa [f,hy] using Classical.choose_spec (outputs r (hv y hy))
  have hm := OutputGrowth.map_unique f nd (by
    intro i h j g e
    apply hi _ h _ g
    have t := (hf i h).1
    rw [e] at t
    exact ticket_unique r t (hf j g).1)
  have hb := Checks.pigeonBound (p:=List.range (peak (spanW (v x)))) hm (by
    intro i h
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (Nat.lt_of_lt_of_le (hf y hy).2 (span_bound r (hv _ hy))))
  simpa using hb

end LinearDegree
