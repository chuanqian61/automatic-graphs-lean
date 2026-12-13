import PortsParameter

/- A fixed raw DFA for the initial block followed by any fixed regular
suffix. This header phase does not inspect width parity; the (possibly
odd) initial row has at least one padding symbol. -/
namespace PortsFront
open Machines PortsTrace
variable {A : Type}

/-- Gaps are paired exterior blanks. The data coding is head cell,
three one-columns with D=1, b one-columns with D=0, then nonempty
padding. End is a delimiter. -/
structure Letters (A : Type) where
  gap : A
  start : A
  info : A
  omega : A
  alpha : A
  beta : A
  stop : A
  hg : gap ≠ start
  ha : alpha ≠ beta
  hb : beta ≠ stop

abbrev State (d : DFA A) := Fin 8 ⊕ d.S
variable (T : Letters A) (d : DFA A)
def delta [DecidableEq A] : State d → A → State d
  | .inr q, a => .inr (d.step q a)
  | .inl 0, a => if a=T.gap then .inl 0 else if a=T.start then .inl 1 else .inl 7
  | .inl 1, a => if a=T.info then .inl 2 else .inl 7
  | .inl 2, a => if a=T.omega then .inl 3 else .inl 7
  | .inl 3, a => if a=T.omega then .inl 4 else .inl 7
  | .inl 4, a => if a=T.omega then .inl 5 else .inl 7
  | .inl 5, a => if a=T.alpha then .inl 5 else if a=T.beta then .inl 6 else .inl 7
  | .inl 6, a => if a=T.beta then .inl 6 else if a=T.stop then .inr d.init else .inl 7
  | .inl 7, _ => .inl 7

def finish : State d → Bool
  | .inl _ => false
  | .inr q => d.out q

variable [DecidableEq A]
def front : DFA A :=
  ⟨_,TapePatterns.alphabetSum (finTable 8) d.tab,.inl 0,delta T d,finish d⟩

def accepts (q : State d) (w : List A) :=
  finish d (w.foldl (delta T d) q) = true

theorem dead (w : List A) : ¬ accepts T d (.inl 7) w := by
  induction w with
  | nil => exact Bool.noConfusion
  | cons _ _ ih => exact ih

theorem ready (q : d.S) (w : List A) :
    accepts T d (.inr q) w ↔ d.out (w.foldl d.step q) = true := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => exact ih (d.step q a)

theorem must (i j : Fin 8) (a : A)
    (step : ∀ c, delta T d (.inl i) c = if c=a then .inl j else .inl 7)
    (w : List A) :
    accepts T d (.inl i) w ↔ ∃ v, w = a::v ∧ accepts T d (.inl j) v := by
  cases w with
  | nil => simp [accepts,finish]
  | cons b v =>
    change accepts T d (delta T d (.inl i) b) v ↔ _
    by_cases h : b=a <;> simp [step,h,dead]

theorem skip (i : Fin 8) (j : State d) (a b : A) (hne : a≠b)
    (step : ∀ c, delta T d (.inl i) c = if c=a then .inl i else if c=b then j else .inl 7)
    (w : List A) :
    accepts T d (.inl i) w ↔ ∃ n v, w = List.replicate n a ++ b::v ∧ accepts T d j v := by
  constructor
  · induction w with
    | nil => intro h;exact Bool.noConfusion h
    | cons x w ih =>
      intro h
      change accepts T d (delta T d (.inl i) x) w at h
      rw [step] at h
      split at h
      · rename_i he
        obtain ⟨n,v,hv,hq⟩ := ih h
        exact ⟨n+1,v,by rw [List.replicate_succ,he,hv,List.cons_append],hq⟩
      · split at h
        · rename_i he
          exact ⟨0,w,by simp [he],h⟩
        · exact (dead T d _ h).elim
  · rintro ⟨n,v,rfl,hv⟩
    induction n with
    | zero =>
      change accepts T d (delta T d (.inl i) b) v
      simpa [step,hne.symm]
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append]
      change accepts T d (delta T d (.inl i) a) _
      simpa [step]

def raw (k b z : Nat) (w : List A) :=
  List.replicate k T.gap ++ T.start :: T.info :: T.omega :: T.omega :: T.omega ::
    (List.replicate b T.alpha ++ T.beta :: (List.replicate z T.beta ++ T.stop::w))

theorem exact_front (w : List A) :
    acc (front T d) w ↔ ∃ k b z v, w = raw T k b z v ∧ acc d v := by
  change accepts T d (.inl 0) w ↔ _
  rw [skip T d 0 (.inl 1) T.gap T.start T.hg (fun _ => rfl)]
  simp only [must T d 1 2 T.info (fun _ => rfl),must T d 2 3 T.omega (fun _ => rfl),
    must T d 3 4 T.omega (fun _ => rfl),must T d 4 5 T.omega (fun _ => rfl),
    skip T d 5 (.inl 6) T.alpha T.beta T.ha (fun _ => rfl),
    skip T d 6 (.inr d.init) T.beta T.stop T.hb (fun _ => rfl), ready]
  constructor
  · rintro ⟨k,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,b,_,rfl,z,v,rfl,h⟩
    exact ⟨k,b,z,v,rfl,h⟩
  · rintro ⟨k,b,z,v,rfl,h⟩
    exact ⟨k,_,rfl,_,rfl,_,rfl,_,rfl,_,rfl,b,_,rfl,z,v,rfl,h⟩

def late : State d → Prop
  | .inl i => i.val ≥ 5
  | .inr _ => True

theorem stays {q : State d} (h : late d q) (a : A) : late d (delta T d q a) := by
  obtain (i|u) := q
  · have h' : i = 5 ∨ i = 6 ∨ i = 7 := by
      change i.val ≥ 5 at h
      omega
    rcases h' with rfl|rfl|rfl <;> simp only [delta] <;>
      (repeat' split) <;> simp [late] <;> decide
  · trivial

theorem transient4 : transient (front T d) (.inl 4) := by
  intro a w he
  have hh : late d (w.foldl (delta T d) (delta T d (.inl 4) a)) := by
    have h0 : late d (delta T d (.inl 4) a) := by
      simp only [delta]
      split <;> simp [late] <;> decide
    generalize delta T d (.inl 4) a = s at *
    clear he
    induction w generalizing s with
    | nil => exact h0
    | cons b w ih => exact ih _ (stays T d h0 b)
  change w.foldl (delta T d) (delta T d (.inl 4) a) = _ at he
  rw [he] at hh
  exact (by simp [late] <;> decide : ¬late d (.inl 4)) hh

theorem front_pos (k : Nat) : (List.replicate k T.gap).foldl (delta T d) (.inl 0) = .inl 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.foldl_cons,delta,if_pos rfl];exact ih

theorem raw_select (k b z : Nat) (v : List A) :
    selected (front T d) (.inl 4) T.omega T.alpha T.beta b (raw T k b z v) := by
  refine ⟨List.replicate k T.gap ++ [T.start,T.info,T.omega,T.omega],List.replicate z T.beta ++ T.stop::v,?_,?_⟩
  · simp [front,List.foldl_append,front_pos,delta,T.hg.symm]
  · simp [raw,PortsRC.piece,List.append_assoc]

theorem match_omega : (front T d).step (.inl 4) T.omega = .inl 5 := by simp [front,delta]
theorem match_alpha : (front T d).step (.inl 5) T.alpha = .inl 5 := by simp [front,delta]

theorem exact_selected (w : List A) (b : Nat) :
    (acc (front T d) w ∧ selected (front T d) (.inl 4) T.omega T.alpha T.beta b w) ↔
      ∃ k z v, w = raw T k b z v ∧ acc d v := by
  rw [exact_front]
  constructor
  · rintro ⟨⟨k,c,z,v,rfl,h⟩,hh⟩
    have he := single_parameter (transient4 T d) T.ha hh (raw_select T d k c z v)
    exact ⟨k,z,v,by rw [he],h⟩
  · rintro ⟨k,z,v,rfl,h⟩
    exact ⟨⟨k,b,z,v,rfl,h⟩,raw_select T d k b z v⟩
#print axioms exact_selected
end PortsFront
