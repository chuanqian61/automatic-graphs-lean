import Collision
namespace RawHistory
open History Machines
variable {A C : Type}

/-- Row-code grammar requires blank only for exterior padding. -/
structure Encoding (A C : Type) where
  blank : A
  row : Row C → List A
  legal : Row C → Prop
  width : ∀ r, legal r → (row r).length = r.size
  positive : ∀ r, legal r → 0 < r.size
  fresh : ∀ r, legal r → blank ∉ row r

def EWord (e : Encoding A C) (w : Word C) :=
  padWord e.blank (List.flatMap e.row) w

def PullbackEdge (e : Encoding A C) (s : C) (R : C → C → Prop)
    (x y : List A) : Prop :=
  ∃ p q : Word C, Edge s R p q ∧ (∀ r ∈ p.data, e.legal r) ∧
    (∀ r ∈ q.data, e.legal r) ∧ x = EWord e p ∧ y = EWord e q

def initial (e : Encoding A C) (u : Row C) :=
  List.zip (e.row u) (List.replicate u.size e.blank)

def middle (e : Encoding A C) (x y : Row C) :=
  List.zip (e.row x) (e.row y)

def final (e : Encoding A C) (z : Row C) :=
  List.zip (List.replicate z.size e.blank) (e.row z)

def overlap (e : Encoding A C) (R : C → C → Prop) :
    List (A × A) → List (Row C) → List (Row C) → Prop
  | [], [], [] => True
  | w, x::xs, y::ys => ∃ v, e.legal x ∧ e.legal y ∧
      R y.payload x.payload ∧ x.tick = y.tick+1 ∧ x.size = y.size ∧
      w = middle e x y ++ v ∧ overlap e R v xs ys
  | _, _, _ => False

def Grammar (e : Encoding A C) (s : C) (R : C → C → Prop) (w : List (A × A)) :=
  ∃ (a b : Nat) (u z : Row C) (xs ys : List (Row C)) (v : List (A × A)),
    e.legal u ∧ e.legal z ∧ u.payload = s ∧ u.tick = 0 ∧ z.size = z.tick+3 ∧
    overlap e R v xs ys ∧ w = List.replicate a (e.blank,e.blank) ++
      initial e u ++ v ++ final e z ++ List.replicate b (e.blank,e.blank)

theorem zipJoin {B : Type} (p : List A) (q : List B) (x : List A) (y : List B)
    (h : p.length = q.length) :
    List.zip (p ++ x) (q ++ y) = List.zip p q ++ List.zip x y := by
  induction p generalizing q with
  | nil => cases q <;> simp_all
  | cons a ps ih =>
    cases q with
    | nil => simp at h
    | cons b qs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih qs h]

theorem overlap_sound (e : Encoding A C) {R : C → C → Prop}
    {w : List (A × A)} {xs ys : List (Row C)}
    (h : overlap e R w xs ys) :
    Across R xs ys ∧ (∀ r ∈ xs, e.legal r) ∧ (∀ r ∈ ys, e.legal r) ∧
      w = List.zip (xs.flatMap e.row) (ys.flatMap e.row) := by
  induction xs generalizing w ys with
  | nil =>
    cases ys <;> cases w <;> simp_all [overlap,Across.nil]
  | cons x xs ih =>
    cases ys with
    | nil => simp [overlap] at h
    | cons y ys =>
      rw [overlap] at h
      obtain ⟨v,hx,hy,hr,ht,hs,rfl,hh⟩ := h
      obtain ⟨ha,hxs,hys,hv⟩ := ih hh
      refine ⟨Across.add hr ht hs ha, ?_, ?_, ?_⟩
      · intro r hr; rcases List.mem_cons.mp hr with rfl|hr; exact hx; exact hxs r hr
      · intro r hr; rcases List.mem_cons.mp hr with rfl|hr; exact hy; exact hys r hr
      · rw [hv]
        simp only [List.flatMap_cons,middle]
        rw [zipJoin _ _ _ _ (by rw [e.width x hx,e.width y hy,hs])]

theorem overlap_complete (e : Encoding A C) {R : C → C → Prop}
    {xs ys : List (Row C)} (h : Across R xs ys)
    (hx : ∀ r ∈ xs, e.legal r) (hy : ∀ r ∈ ys, e.legal r) :
    overlap e R (List.zip (xs.flatMap e.row) (ys.flatMap e.row)) xs ys := by
  induction h with
  | nil => trivial
  | @add x y xs ys hr ht hs h ih =>
    have ex := hx x (by simp)
    have ey := hy y (by simp)
    have exs : ∀ r ∈ xs, e.legal r := by intro r hm; exact hx r (by simp [hm])
    have eys : ∀ r ∈ ys, e.legal r := by intro r hm; exact hy r (by simp [hm])
    have he : (e.row x).length = (e.row y).length := by rw [e.width x ex,e.width y ey,hs]
    rw [overlap]
    show ∃ v, e.legal x ∧ e.legal y ∧ R y.payload x.payload ∧
      x.tick = y.tick+1 ∧ x.size = y.size ∧
      List.zip ((x::xs).flatMap e.row) ((y::ys).flatMap e.row) =
        middle e x y ++ v ∧ overlap e R v xs ys
    exact ⟨_, ex,ey,hr,ht,hs,by simp [zipJoin _ _ _ _ he,middle],ih exs eys⟩
theorem row_lengths (e : Encoding A C) {R : C → C → Prop}
    {xs ys : List (Row C)} (h : Across R xs ys)
    (hx : ∀ r ∈ xs, e.legal r) (hy : ∀ r ∈ ys, e.legal r) :
    (xs.flatMap e.row).length = (ys.flatMap e.row).length := by
  induction h with
  | nil => rfl
  | @add x y xs ys hr ht hs h ih =>
    have ex := hx x (by simp)
    have ey := hy y (by simp)
    have exs : ∀ r ∈ xs, e.legal r := by intro r hm; exact hx r (by simp [hm])
    have eys : ∀ r ∈ ys, e.legal r := by intro r hm; exact hy r (by simp [hm])
    simp only [List.flatMap_cons,List.length_append,e.width x ex,e.width y ey,hs,ih exs eys]

theorem zipBlank (a : A) (n : Nat) :
    List.zip (List.replicate n a) (List.replicate n a) = List.replicate n (a,a) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]

theorem repAdd (a : A) (n m : Nat) :
    List.replicate (n+m) a = List.replicate n a ++ List.replicate m a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show n+1+m = (n+m)+1 by omega,List.replicate_succ,List.replicate_succ,ih]
    rfl

theorem zipLayout (e : Encoding A C) {R : C → C → Prop} {xs ys : List (Row C)}
    (h : Across R xs ys) (hx : ∀ r ∈ xs, e.legal r) (hy : ∀ r ∈ ys, e.legal r)
    (a b : Nat) (u z : Row C) (hu : e.legal u) (hz : e.legal z) :
    List.zip (EWord e ⟨a,u::xs,z.size+b⟩) (EWord e ⟨a+u.size,ys++[z],b⟩) =
      List.replicate a (e.blank,e.blank) ++ initial e u ++
        List.zip (xs.flatMap e.row) (ys.flatMap e.row) ++ final e z ++
        List.replicate b (e.blank,e.blank) := by
  simp only [EWord,padWord,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.append_nil,repAdd]
  simp only [List.append_assoc]
  rw [zipJoin _ _ _ _ (by simp), zipBlank,
    zipJoin _ _ _ _ (by simp [e.width u hu]),
    zipJoin _ _ _ _ (row_lengths e h hx hy),
    zipJoin _ _ _ _ (by simp [e.width z hz]), zipBlank]
  simp [initial,final,List.append_assoc]

theorem grammar_complete (e : Encoding A C) {s : C} {R : C → C → Prop}
    {x y : List A} (h : PullbackEdge e s R x y) :
    Grammar e s R (List.zip x y) := by
  obtain ⟨p,q,he,hp,hq,rfl,rfl⟩ := h
  cases he with
  | pack a b u z xs ys hu ht hz ha =>
    have eu := hp u (by simp)
    have ez := hq z (by simp)
    have ex : ∀ r ∈ xs, e.legal r := by intro r hr; exact hp r (by simp [hr])
    have ey : ∀ r ∈ ys, e.legal r := by intro r hr; exact hq r (by simp [hr])
    exact ⟨a,b,u,z,xs,ys,_,eu,ez,hu,ht,hz,
      overlap_complete e ha ex ey,zipLayout e ha ex ey a b u z eu ez⟩

theorem zip_lengths {B : Type} (x : List A) (y : List B)
    (h : x.length = y.length) :
    (List.zip x y).map Prod.fst = x ∧ (List.zip x y).map Prod.snd = y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a xs ih =>
    cases y with
    | nil => simp at h
    | cons b ys =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      obtain ⟨hx,hy⟩ := ih ys h
      simp [hx,hy]

theorem layout_lengths (e : Encoding A C) {R : C → C → Prop} {xs ys : List (Row C)}
    (h : Across R xs ys) (hx : ∀ r ∈ xs, e.legal r) (hy : ∀ r ∈ ys, e.legal r)
    (a b : Nat) (u z : Row C) (hu : e.legal u) (hz : e.legal z) :
    (EWord e ⟨a,u::xs,z.size+b⟩).length = (EWord e ⟨a+u.size,ys++[z],b⟩).length := by
  simp only [EWord,padWord,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
    List.append_nil,List.length_append,List.length_replicate,e.width u hu,e.width z hz,
    row_lengths e h hx hy]
  omega

theorem grammar_sound (e : Encoding A C) {s : C} {R : C → C → Prop}
    {x y : List A} (hl : x.length = y.length) (h : Grammar e s R (List.zip x y)) :
    PullbackEdge e s R x y := by
  obtain ⟨a,b,u,z,xs,ys,v,eu,ez,hu,ht,hz,hv,hw⟩ := h
  obtain ⟨ha,ex,ey,rfl⟩ := overlap_sound e hv
  have hw' := zipLayout e ha ex ey a b u z eu ez
  have en := layout_lengths e ha ex ey a b u z eu ez
  have hh := hw.trans hw'.symm
  have hx := (zip_lengths x y hl).1.symm.trans
    ((congrArg (List.map Prod.fst) hh).trans (zip_lengths _ _ en).1)
  have hy := (zip_lengths x y hl).2.symm.trans
    ((congrArg (List.map Prod.snd) hh).trans (zip_lengths _ _ en).2)
  refine ⟨_,_,Edge.pack a b u z xs ys hu ht hz ha,?_,?_,hx,hy⟩

  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · exact eu
    · exact ex r hr
  · intro r hr
    rcases List.mem_append.mp hr with hr|hr
    · exact ey r hr
    · obtain rfl := List.mem_singleton.mp hr
      exact ez

theorem raw_bridge (e : Encoding A C) (s : C) (R : C → C → Prop) (x y : List A) :
    (x.length = y.length ∧ Grammar e s R (List.zip x y)) ↔ PullbackEdge e s R x y := by
  refine ⟨fun ⟨hl,h⟩ => grammar_sound e hl h,?_⟩
  intro h
  refine ⟨?_,grammar_complete e h⟩
  obtain ⟨p,q,he,hp,hq,rfl,rfl⟩ := h
  cases he with
  | pack a b u z xs ys hu ht hz ha =>
    exact layout_lengths e ha
      (fun r hr => hp r (by simp [hr])) (fun r hr => hq r (by simp [hr]))
      a b u z (hp u (by simp)) (hq z (by simp))

def leading [DecidableEq A] (blank : A) : List A → Nat
  | [] => 0
  | a::xs => if a = blank then 1 + leading blank xs else 0

theorem lead_blanks [DecidableEq A] (blank : A) (n : Nat) (body : List A) :
    leading blank (List.replicate n blank ++ body) = n + leading blank body := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ,leading,ih]
    omega

theorem lead_EWord [DecidableEq A] (e : Encoding A C) (a b : Nat)
    (r : Row C) (rs : List (Row C)) (hr : e.legal r) :
    leading e.blank (EWord e ⟨a,r::rs,b⟩) = a := by
  have hn : e.row r ≠ [] := by
    intro hh
    have hw := e.width r hr
    have hp := e.positive r hr
    simp [hh] at hw
    omega
  obtain ⟨c,cs,hc⟩ := List.exists_cons_of_ne_nil hn
  have hf : c ≠ e.blank := by
    intro h
    have hb := e.fresh r hr
    simp [hc,h] at hb
  simp [EWord,padWord,List.flatMap_cons,lead_blanks,hc,leading,hf]

theorem no_loops [DecidableEq A] (e : Encoding A C) {s : C} {R : C → C → Prop}
    {x : List A} (h : PullbackEdge e s R x x) : False := by
  obtain ⟨p,q,he,hp,hq,hx,hy⟩ := h
  cases he with
  | pack a b u z xs ys hu ht hz ha =>
    have h0 : leading e.blank x = a := by
      rw [hx,lead_EWord e a (z.size+b) u xs (hp u (by simp))]
    have h1 : leading e.blank x = a+u.size := by
      rw [hy]
      cases ys with
      | nil => exact lead_EWord e _ _ _ _ (hq z (by simp))
      | cons y ys => exact lead_EWord e _ _ _ _ (hq y (by simp))
    have hp0 := e.positive u (hp u (by simp))
    omega

theorem collision_on_grammar (e : Encoding A C) {s : C} {R : C → C → Prop}
    (hn : ¬ ∃ t, TerminalAt R s t)
    {size : C → Nat} {b : Nat} (small : size s ≤ b)
    (bound : ∀ x y, R x y → size y ≤ size x + b)
    (fit_legal : ∀ r, History.fits size b r → e.legal r)
    (d : DFA A) :
    ∃ x y : List A, (x.length = y.length ∧ Grammar e s R (List.zip x y)) ∧
      x.foldl d.step d.init = y.foldl d.step d.init := by
  obtain ⟨p,q,hp,ep,eq,he⟩ :=
    raw_collision hn small bound e.blank (List.flatMap e.row) d
  refine ⟨EWord e p,EWord e q,(raw_bridge e s R _ _).mpr ?_,he⟩
  exact ⟨p,q,hp,fun r hr => fit_legal r (ep r hr),
    fun r hr => fit_legal r (eq r hr),rfl,rfl⟩

/-- The history-free row alphabet: distinct exterior blank, delimiters,
    and a fixed-size payload tuple with one clock bit per data column. -/
inductive RowSymbol (A : Type) (block : Nat) where
  | blank
  | start
  | stop
  | data (payload : Fin block → Option A) (clock : Bool)

def encodeRow (b : Nat) (r : Row (List A)) : List (RowSymbol A b) :=
  [.start] ++ (List.range (r.size - 2)).map (fun j =>
    .data (fun k => r.payload[j * b + k.val]?) (decide (j < r.tick + 1))) ++ [.stop]

theorem encodeRow_length (b : Nat) (r : Row (List A)) (h : 2 ≤ r.size) :
    (encodeRow b r).length = r.size := by
  simp [encodeRow]
  omega

theorem encodeRow_fresh (b : Nat) (r : Row (List A)) :
    RowSymbol.blank ∉ encodeRow b r := by
  simp [encodeRow]

def concrete (b : Nat) : Encoding (RowSymbol A b) (List A) where
  blank := .blank
  row := encodeRow b
  legal := History.fits List.length b
  width := by intro r hr; exact encodeRow_length _ _ (by have h := hr.1; omega)
  positive := by intro r hr; have h := hr.1; omega
  fresh := fun r _ => encodeRow_fresh b r

theorem clock_full_iff (b : Nat) (r : Row (List A))
    (h : History.fits List.length b r) :
    (∀ j ∈ List.range (r.size-2), (decide (j < r.tick+1) : Bool) = true) ↔
      r.size = r.tick+3 := by
  have hr := h.1
  constructor
  · intro hh
    apply Classical.byContradiction
    intro hn
    have hj : r.tick+1 < r.size-2 := by omega
    have hm := hh (r.tick+1) (List.mem_range.mpr hj)
    simp at hm
  · intro he j hj
    have ht := List.mem_range.mp hj
    apply decide_eq_true
    omega

#print axioms raw_bridge
#print axioms no_loops
#print axioms collision_on_grammar
#print axioms clock_full_iff
end RawHistory
