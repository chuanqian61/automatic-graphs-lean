import GapPlaces
import GraphFiniteness
namespace Gap
open Machines
variable {A : Type}
namespace Mark
variable (m : Mark A) (a : Table A)
abbrev Color := m.Idx → Option A

def palette : Table m.Color :=
  trackTable (optionTable a) (m.q * m.cap + 1)

def classDFA (c : m.Color) : DFA A :=
  let _ := (m.palette a).eq
  ⟨m.Pool,m.banks a,m.empty,m.tick a,fun s => decide (m.colorAt a s = c)⟩

def classes : List (DFA A) := (m.palette a).values.map (m.classDFA a)

theorem class_ok (c : m.Color) (x : List A) :
    acc (m.classDFA a c) x ↔ m.colorAt a (m.run a x) = c := by
  let _ := (m.palette a).eq
  exact decide_eq_true_iff

theorem observe (hb : m.Bdd m.cap) (u s : List A)
    (h : m.valid (u.foldl m.d.step m.d.init) s = true) :
    m.colorAt a (m.run a (u++s)) (m.alloc a (m.run a u).2) = s.head? := by
  cases s with
  | nil => rw [List.append_nil]; exact m.terminal a hb u
  | cons x v => exact m.marked a hb u x v h

end Mark

theorem split_diff (x y : List A) (ne : x ≠ y) :
    ∃ u s t, x = u++s ∧ y = u++t ∧ s.head? ≠ t.head? := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => contradiction
    | cons a y => exact ⟨[],[],a::y,rfl,rfl,by simp⟩
  | cons a x ih =>
    cases y with
    | nil => exact ⟨[],a::x,[],rfl,rfl,by simp⟩
    | cons b y =>
      by_cases h : a = b
      · subst b
        obtain ⟨u,s,t,rfl,rfl,hd⟩ := ih y (fun eq => ne (congrArg (List.cons a) eq))
        exact ⟨a::u,s,t,by simp,by simp,hd⟩
      · exact ⟨[],a::x,b::y,rfl,rfl,by simp [h]⟩

def Simple (v : DFA A) (e : DFA (PadPair A)) :=
  ∀ x y, acc v x → acc v y → acc e (zipPad x y) → x ≠ y ∧ acc e (zipPad y x)

theorem separate (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (hs : Simple v e) (k : Nat) (h : WithinK v e k)
    (x y : List A) (vx : acc v x) (vy : acc v y) (exy : acc e (zipPad x y)) :
    let m := graphMark a (within v e)
    m.colorAt a (m.run a x) ≠ m.colorAt a (m.run a y) := by
  let m := graphMark a (within v e)
  change m.colorAt a (m.run a x) ≠ m.colorAt a (m.run a y)
  have hb : m.Bdd m.cap := m.compress k ((exact_k a v e k).mpr h)
  obtain ⟨ne,eyx⟩ := hs x y vx vy exy
  obtain ⟨u,s,t,rfl,rfl,diff⟩ := split_diff x y ne
  have hx := m.observe a hb u s ((graphMark_ok a (within v e) u s).mpr
    ⟨t,(within_zip _ _ _ _).mpr ⟨vx,vy,exy⟩,diff⟩)
  have hy := m.observe a hb u t ((graphMark_ok a (within v e) u t).mpr
    ⟨s,(within_zip _ _ _ _).mpr ⟨vy,vx,eyx⟩,Ne.symm diff⟩)
  intro he
  exact diff (hx.symm.trans ((congrFun he _).trans hy))

theorem bounded_colors (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (hs : Simple v e) (k : Nat) (h : WithinK v e k) :
    colorCover v e ((graphMark a (within v e)).classes a) := by
  let m := graphMark a (within v e)
  constructor
  · intro x _
    let c := m.colorAt a (m.run a x)
    exact ⟨m.classDFA a c,List.mem_map.mpr ⟨c,(m.palette a).all c,rfl⟩,
      (m.class_ok a c x).mpr rfl⟩
  · intro d hd x y vx vy hx hy he
    obtain ⟨c,_,rfl⟩ := List.mem_map.mp hd
    exact (separate a v e hs k h x y vx vy he)
      (((m.class_ok a c x).mp hx).trans ((m.class_ok a c y).mp hy).symm)

theorem bounded_reg (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (hs : Simple v e) (h : (graphMark a (within v e)).bounded a = true) :
    regularColor v e := by
  obtain ⟨k,hk⟩ := (decide_bounded a v e).mp h
  exact ⟨_,bounded_colors a v e hs k hk⟩

end Gap
