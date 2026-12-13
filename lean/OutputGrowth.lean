import CliqueDecision

/-! A length-preserving deterministic pair scanner has either uniformly bounded
fibres or a linearly growing family on an arithmetic progression. The proof uses
second-letter tries and suffix viability; it need not appeal to Ramsey. -/
namespace OutputGrowth
open Machines
variable {A : Type}
abbrev Machine (A : Type) := DFA (Option A × Option A)
variable (d : Machine A)

def next (p : d.S) (a b : A) := d.step p (some a,some b)
def run (p : d.S) (x y : List A) := (zipPad x y).foldl d.step p
def accepts (p : d.S) (x y : List A) :=
  x.length = y.length ∧ d.out (run d p x y) = true

@[simp] theorem run_cons (p : d.S) (a b : A) (x y : List A) :
    run d p (a::x) (b::y) = run d (next d p a b) x y := by simp [run,zipPad,next]
@[simp] theorem accept_cons (p : d.S) (a b : A) (x y : List A) :
    accepts d p (a::x) (b::y) ↔ accepts d (next d p a b) x y := by
  simp [accepts]
theorem prepend {u v : List A} (h : u.length = v.length) (p : d.S) (x y : List A) :
    accepts d p (u++x) (v++y) ↔ accepts d (run d p u v) x y := by
  induction u generalizing p v with
  | nil => cases v <;> simp_all [run,zipPad]
  | cons a u ih =>
    cases v with
    | nil => simp at h
    | cons b v => simpa using ih (by simpa using h : u.length = v.length) (next d p a b)

noncomputable def mask (x : List A) (p : d.S) : Bool := by
  classical
  exact decide (∃ y, accepts d p x y)

@[simp] theorem mask_ok (x : List A) (p : d.S) :
    mask d x p = true ↔ ∃ y, accepts d p x y := by
  classical
  simp [mask]

theorem mask_cons (p : d.S) (a : A) (x : List A) :
    mask d (a::x) p = true ↔ ∃ b, mask d x (next d p a b) = true := by
  simp only [mask_ok]
  constructor
  · rintro ⟨y,h⟩
    cases y with
    | nil => simp [accepts] at h
    | cons b y => exact ⟨b,y,(accept_cons ..).mp h⟩
  · rintro ⟨b,y,h⟩
    exact ⟨b::y,(accept_cons ..).mpr h⟩

theorem mask_pre {x y : List A} (h : mask d x = mask d y) (z : List A) :
    mask d (z++x) = mask d (z++y) := by
  induction z with
  | nil => exact h
  | cons a z ih =>
    funext p
    apply Bool.eq_iff_iff.mpr
    simp only [List.cons_append,mask_cons,ih]

def forks (p : d.S) (a : A) (x : List A) :=
  ∃ b c, b ≠ c ∧ mask d x (next d p a b) = true ∧ mask d x (next d p a c) = true

theorem alternative {p : d.S} {a : A} {x : List A} (h : forks d p a x) (b : A) :
    ∃ c, c ≠ b ∧ mask d x (next d p a c) = true := by
  obtain ⟨c,e,ne,hc,he⟩ := h
  by_cases h : c=b
  · subst b; exact ⟨e,Ne.symm ne,he⟩
  · exact ⟨c,h,hc⟩

def raises (p : d.S) :=
  ∃ a b : Nat, 0 < b ∧ ∀ n : Nat, ∃ x : List A, ∃ ys : List (List A),
    x.length = a + b*n ∧ ys.Nodup ∧ ys.length = n+1 ∧ ∀ y ∈ ys, accepts d p x y

theorem map_unique {X Y : Type} {l : List X} (f : X → Y) (hl : l.Nodup)
    (hi : ∀ i ∈ l, ∀ j ∈ l, f i = f j → i = j) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons j l ih =>
    obtain ⟨hn,hs⟩ := List.nodup_cons.mp hl
    refine List.nodup_cons.mpr ⟨?_,ih hs (fun x hx y hy =>
      hi x (by simp [hx]) y (by simp [hy]))⟩
    intro h
    obtain ⟨i,hm,hi'⟩ := List.mem_map.mp h
    exact hn ((hi i (by simp [hm]) j (by simp) hi') ▸ hm)

theorem raises_pre {p : d.S} {a b : A} (h : raises d (next d p a b)) : raises d p := by
  obtain ⟨l,k,hk,H⟩ := h
  refine ⟨l+1,k,hk,fun n => ?_⟩
  obtain ⟨x,ys,hx,hd,hl,hy⟩ := H n
  refine ⟨a::x,ys.map (b::·),by simp;omega,
    map_unique _ hd (fun i _ j _ e => (List.cons.inj e).2),by simp [hl],?_⟩
  intro y h
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  exact (accept_cons ..).mpr (hy z hz)

theorem pump {p : d.S} {a b : A} {u v w : List A}
    (len : u.length=v.length) (loop : run d (next d p a b) u v=p)
    (eq : mask d w = mask d (a::(u++w))) (fork : forks d p a (u++w)) :
    raises d p := by
  have aux (n : Nat) : ∃ x : List A, ∃ ys : List (List A),
      mask d x = mask d w ∧ x.length = w.length + (u.length+1)*n ∧ ys.Nodup ∧
      ys.length = n+1 ∧ ∀ y ∈ ys, accepts d p x y := by
    induction n with
    | zero =>
      obtain ⟨c,_,hc⟩ := alternative d fork b
      have hw : mask d w p = true := by rw [eq,mask_cons]; exact ⟨c,hc⟩
      obtain ⟨z,hz⟩ := (mask_ok ..).mp hw
      exact ⟨w,[z],rfl,by simp,by simp,by simp,by simpa⟩
    | succ n ih =>
      obtain ⟨x,ys,mx,hx,nd,le,ok⟩ := ih
      obtain ⟨c,ne,hc⟩ := alternative d fork b
      rw [← mask_pre d mx u] at hc
      obtain ⟨z,hz⟩ := (mask_ok ..).mp hc
      let ys' := ys.map (fun y => (b::v)++y)
      have hnd : ys'.Nodup := map_unique _ nd (fun i _ j _ e => List.append_cancel_left e)
      have hn : c::z ∉ ys' := by
        intro h
        obtain ⟨i,_,he⟩ := List.mem_map.mp h
        exact ne (List.cons.inj he).1.symm
      refine ⟨a::(u++x),(c::z)::ys',?_,?_,List.nodup_cons.mpr ⟨hn,hnd⟩,by simp [ys',le],?_⟩
      · exact (mask_pre d mx (a::u)).trans eq.symm
      · simp only [List.length_cons,List.length_append,Nat.mul_succ];omega
      · intro y hy
        rcases List.mem_cons.mp hy with h | h
        · subst y; exact (accept_cons ..).mpr hz
        · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
          rw [List.cons_append,accept_cons,prepend d len,loop]
          exact ok i hi
  refine ⟨w.length,u.length+1,by omega,fun n => ?_⟩
  obtain ⟨x,ys,_,rest⟩ := aux n
  exact ⟨x,ys,rest⟩

end OutputGrowth

namespace OutputGrowth
open Machines
open scoped Classical
variable {A : Type}
variable (d : Machine A)

abbrev Cut := d.S × (d.S → Bool)
def cuts : Table (Cut d) := prod d.tab (powers d.tab)
def capacity := d.tab.values.length * 2 ^ d.tab.values.length

theorem cuts_size : (cuts d).values.length = capacity d := by
  let _ := d.tab.eq
  have h : ∀ l : List d.S, (bits l).length = 2 ^ l.length := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [bits,List.length_cons,Nat.pow_succ,← ih]
      generalize bits l = m
      clear ih
      induction m with
      | nil => simp
      | cons b m k => simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,List.length_nil,k];omega
  change (d.tab.values.flatMap (fun p => (bits d.tab.values).map (fun b => (p,b)))).length =
    d.tab.values.length * 2^d.tab.values.length
  rw [← h]
  generalize bits d.tab.values = f
  generalize d.tab.values = l
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]

noncomputable def path : d.S → List A → List A → List (Cut d)
  | p,a::x,b::y =>
      if forks d p a x then (p,mask d (a::x))::path (next d p a b) x y
      else path (next d p a b) x y
  | _,_,_ => []

theorem visit {p q : d.S} {x y : List A} {m : d.S → Bool} (h : (q,m) ∈ path d p x y) :
    ∃ u v w, x = u++w ∧ u.length = v.length ∧ run d p u v = q ∧ mask d w = m := by
  induction x generalizing p y with
  | nil => simp [path] at h
  | cons a x ih =>
    cases y with
    | nil => simp [path] at h
    | cons b y =>
      have go (hh : (q,m) ∈ path d (next d p a b) x y) :
          ∃ u v w, a::x = u++w ∧ u.length = v.length ∧ run d p u v = q ∧ mask d w = m := by
        obtain ⟨u,v,w,hx,l,r,e⟩ := ih hh
        exact ⟨a::u,b::v,w,by simp [hx],by simp [l],by simpa using r,e⟩
      rw [path] at h
      split at h
      · rcases List.mem_cons.mp h with he|hm
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
          exact ⟨[],[],a::x,rfl,rfl,by simp [run,zipPad],rfl⟩
        · exact go hm
      · exact go h

theorem simple {p : d.S} {x y : List A} (h : ¬ raises d p) : (path d p x y).Nodup := by
  induction x generalizing p y with
  | nil => simp [path]
  | cons a x ih =>
    cases y with
    | nil => simp [path]
    | cons b y =>
      have tail : (path d (next d p a b) x y).Nodup :=
        ih (fun h' => h (raises_pre d h'))
      rw [path]
      split
      · next fork =>
        refine List.nodup_cons.mpr ⟨?_,tail⟩
        intro hm
        obtain ⟨u,v,w,hx,l,r,e⟩ := visit d hm
        subst x
        exact h (pump d l r e fork)
      · exact tail

theorem path_bound {p : d.S} (h : ¬ raises d p) (x y : List A) :
    (path d p x y).length ≤ capacity d := by
  let _ := (cuts d).eq
  rw [← cuts_size]
  exact Checks.pigeonBound (simple d h) (fun z _ => (cuts d).all z)

noncomputable def code (z : A) : d.S → List A → List A → Nat → List A
  | p,a::x,b::y,n =>
      if forks d p a x then (b::code z (next d p a b) x y (n-1)).take n
      else code z (next d p a b) x y n
  | _,_,_,n => List.replicate n z

theorem code_length (z : A) (p : d.S) (x y : List A) (n : Nat) : (code d z p x y n).length = n := by
  induction x generalizing p y n with
  | nil => simp [code]
  | cons a x ih =>
    cases y with
    | nil => simp [code]
    | cons b y => rw [code]; split <;> simp [ih] <;> omega

theorem code_inj (z : A) {p : d.S} {x u v : List A} {n : Nat}
    (hu : accepts d p x u) (hv : accepts d p x v) (bound : (path d p x u).length ≤ n)
    (h : code d z p x u n = code d z p x v n) : u = v := by
  induction x generalizing p u v n with
  | nil =>
    have eu := hu.1
    have ev := hv.1
    simp only [List.length_nil,eq_comm (a:=0),List.length_eq_zero_iff] at eu ev
    exact eu.trans ev.symm
  | cons a x ih =>
    cases u with
    | nil => simp [accepts] at hu
    | cons b u =>
      cases v with
      | nil => simp [accepts] at hv
      | cons c v =>
        rw [accept_cons] at hu hv
        rw [code,code] at h
        rw [path] at bound
        by_cases H : forks d p a x
        · rw [if_pos H,if_pos H] at h
          rw [if_pos H,List.length_cons] at bound
          cases n with
          | zero => omega
          | succ n =>
            have aux (q : d.S) (y : List A) : (code d z q x y n).take n = code d z q x y n :=
              List.take_of_length_le (Nat.le_of_eq (code_length ..))
            simp only [Nat.add_sub_cancel,List.take_succ_cons,aux,List.cons.injEq] at h
            obtain ⟨rfl,h⟩ := h
            exact congrArg (b::·) (ih hu hv (by omega) h)
        · rw [if_neg H,if_neg H] at h
          rw [if_neg H] at bound
          have eq : b=c := by
            apply Classical.byContradiction; intro ne
            exact H ⟨b,c,ne,(mask_ok ..).mpr ⟨u,hu⟩,(mask_ok ..).mpr ⟨v,hv⟩⟩
          subst c
          exact congrArg (b::·) (ih hu hv bound h)

theorem bounded (a : Table A) (z : A) (p : d.S) (h : ¬ raises d p)
    (x : List A) (ys : List (List A)) (nd : ys.Nodup) (hy : ∀ y ∈ ys, accepts d p x y) :
    ys.length ≤ a.values.length ^ capacity d := by
  let _ := a.eq
  let f := fun y => code d z p x y (capacity d)
  have hm := map_unique f nd (fun i hi j hj e =>
    code_inj d z (hy i hi) (hy j hj) (path_bound d h x i) e)
  have hn := Checks.pigeonBound (p:=Checks.vectors a.values (capacity d)) hm (by
    intro t ht
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp ht
    have hl : (f y).length = capacity d := code_length ..
    simpa [hl] using (Checks.vec_mem (p:=a.values) (l:=f y) id a.all))
  simpa only [List.length_map,Checks.vec_len] using hn
end OutputGrowth

namespace OutputGrowth
open Machines
variable {A : Type}
variable (d : Machine A)

/-- Supplying a list of distinct genuine neighbours avoids any choice of a
computable cardinality representation for an infinite graph. -/
def witnesses (x : List A) (ys : List (List A)) :=
  ys.Nodup ∧ ∀ y ∈ ys, acc d (zipPad x y)
def lengthPreserving :=
  ∀ x y, acc d (zipPad x y) → x.length = y.length
def uniformDegree (k : Nat) :=
  ∀ x ys, witnesses d x ys → ys.length ≤ k
def linearFamily :=
  ∃ a b : Nat, 0 < b ∧ ∀ n : Nat, ∃ x ys,
    witnesses d x ys ∧ x.length = a + b*n ∧ ys.length = n+1

theorem dichotomy (a : Table A) (z : A) (hl : lengthPreserving d) :
    uniformDegree d (a.values.length ^ capacity d) ∨ linearFamily d := by
  by_cases h : raises d d.init
  · obtain ⟨k,l,hl,H⟩ := h
    right
    refine ⟨k,l,hl,fun i => ?_⟩
    obtain ⟨x,ys,hx,nd,hy,hh⟩ := H i
    exact ⟨x,ys,⟨nd,fun y hm => (hh y hm).2⟩,hx,hy⟩
  · left
    intro x ys hw
    exact bounded d a z d.init h x ys hw.1
      (fun y hm => ⟨hl _ _ (hw.2 y hm),hw.2 y hm⟩)

def sublinear :=
  ∀ m : Nat, ∃ t : Nat, ∀ x ys, witnesses d x ys → t ≤ x.length → m * ys.length ≤ x.length

theorem sublinear_bound (a : Table A) (z : A) (hl : lengthPreserving d) (hs : sublinear d) :
    uniformDegree d (a.values.length ^ (d.tab.values.length * 2 ^ d.tab.values.length)) := by
  rcases dichotomy d a z hl with h|⟨k,l,hl,h⟩
  · exact h
  · obtain ⟨t,ht⟩ := hs (k+l+1)
    obtain ⟨x,ys,hw,hx,hy⟩ := h t
    have hb : t ≤ l*t := Nat.le_mul_of_pos_left _ hl
    have bad := ht x ys hw (by omega)
    rw [hx,hy,Nat.mul_succ,Nat.add_mul,Nat.add_mul,Nat.one_mul] at bad
    omega

theorem uniform_sublinear {k : Nat} (h : uniformDegree d k) : sublinear d := by
  intro m
  exact ⟨m*k,fun x ys hw hx => Nat.le_trans (Nat.mul_le_mul_left m (h x ys hw)) hx⟩

#print axioms dichotomy
#print axioms sublinear_bound
#print axioms uniform_sublinear
end OutputGrowth

namespace OutputGrowth
open Machines
variable {A : Type}
variable (d : Machine A)

/-- Allow even an empty alphabet. With it only the empty input/output exists;
   max 1 handles the diagonal singleton as well as the empty graph. -/
theorem full_dichotomy (a : Table A) (hl : lengthPreserving d) :
    uniformDegree d (max 1 (a.values.length ^ capacity d)) ∨ linearFamily d := by
  by_cases h : Nonempty A
  · obtain ⟨z⟩ := h
    rcases dichotomy d a z hl with bound|large
    · exact Or.inl (fun x ys hw => Nat.le_trans (bound x ys hw) (Nat.le_max_right _ _))
    · exact Or.inr large
  · left
    intro x ys hys
    let _ := a.eq
    have hm := Checks.pigeonBound (p:=[([] : List A)]) hys.1 (by
      intro y _
      cases y with
      | nil => simp
      | cons b _ => exact False.elim (h ⟨b⟩))
    exact Nat.le_trans hm (Nat.le_max_left _ _)

#print axioms full_dichotomy
end OutputGrowth
