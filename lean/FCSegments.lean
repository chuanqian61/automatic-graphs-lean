import FCRawSwitch

namespace FCSegments
open Machines
variable {A : Type}

/-- A symbol is data or a complete end-of-slot, with no implicit trailing slot. -/
def cut (z : List (List A) × List A) : Option A → List (List A) × List A
  | some a => (z.1,z.2 ++ [a])
  | none => (z.1 ++ [z.2],[])
def splitWords (x : List (Option A)) := x.foldl cut ([],[])
def encode (xs : List (List A)) := xs.flatMap (fun x => x.map some ++ [none])
def liter (s : List (List A) × List A) := encode s.1 ++ s.2.map some

theorem cut_correct (w : List (Option A)) (s : List (List A) × List A) :
    liter (w.foldl cut s) = liter s ++ w := by
  induction w generalizing s with
  | nil => simp
  | cons a w ih =>
    rw [List.foldl_cons,ih]
    cases a <;> simp [liter,cut,encode,List.append_assoc]

theorem parse_letters (y : List A) (s : List (List A) × List A) :
    (y.map some).foldl cut s = (s.1,s.2 ++ y) := by
  induction y generalizing s with
  | nil => simp
  | cons a y ih => simp [ih,cut,List.append_assoc]

theorem parse_slots (xs zs : List (List A)) :
    (encode xs).foldl cut (zs,[]) = (zs ++ xs,[]) := by
  induction xs generalizing zs with
  | nil => simp [encode]
  | cons x xs ih =>
    change ((x.map some ++ [none]) ++ encode xs).foldl cut (zs,[]) = _
    rw [List.foldl_append,List.foldl_append,parse_letters]
    simp [cut,ih,List.append_assoc]

theorem split_exact (w : List (Option A)) (xs : List (List A)) :
    splitWords w = (xs,[]) ↔ w = encode xs := by
  constructor
  · intro h
    have h' := cut_correct w ([],[])
    unfold splitWords at h; rw [h] at h'
    simpa [liter,encode] using h'.symm
  · rintro rfl
    exact (parse_slots _ []).trans rfl

variable (p q : DFA A)
abbrev State := Bool × Bool × Bool × p.S × q.S
def update (s : State p q) : Option A → State p q
  | some a => (s.1,false,s.2.2.1,p.step s.2.2.2.1 a,q.step s.2.2.2.2 a)
  | none => (s.1 && p.out s.2.2.2.1,true,s.2.2.1 ^^ q.out s.2.2.2.2,p.init,q.init)

def closed (s : List (List A) × List A) := !s.1.isEmpty && s.2.isEmpty
def oddCount (xs : List (List A)) := ((xs.filter (fun x => q.out (x.foldl q.step q.init))).length % 2 == 1)
def summary (s : List (List A) × List A) : State p q :=
  (s.1.all (fun x => p.out (x.foldl p.step p.init)),closed s,oddCount q s.1,
   s.2.foldl p.step p.init,s.2.foldl q.step q.init)

theorem parity_snoc (xs : List (List A)) (x : List A) :
    oddCount q (xs++[x]) = (oddCount q xs ^^ q.out (x.foldl q.step q.init)) := by
  cases h : q.out (x.foldl q.step q.init)
  · simp [oddCount,h]
  · simp [oddCount,h]
    apply Bool.eq_iff_iff.mpr; simp; omega

theorem runs (s : List (List A) × List A) (w : List (Option A)) :
    w.foldl (update p q) (summary p q s) = summary p q (w.foldl cut s) := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
    simp only [List.foldl_cons]
    have h : update p q (summary p q s) a = summary p q (cut s a) := by
      cases a <;> simp [update,summary,closed,cut,parity_snoc,List.foldl_append]
    rw [h,ih]

def build (odd : Bool) : DFA (Option A) :=
  ⟨_,prod boolTable (prod boolTable (prod boolTable (prod p.tab q.tab))),
    (true,false,false,p.init,q.init),update p q,
    fun s => s.1 && s.2.1 && (!odd || s.2.2.1)⟩

theorem exact_accept (odd : Bool) (w : List (Option A)) :
    acc (build p q odd) w ↔ ∃ xs : List (List A), w = encode xs ∧ xs ≠ [] ∧
      (∀ x ∈ xs, acc p x) ∧ (odd = true → oddCount q xs = true) := by
  change (build p q odd).out (w.foldl (update p q) (summary p q ([],[]))) = true ↔ _
  rw [runs]
  change (build p q odd).out (summary p q (splitWords w)) = true ↔ _
  simp only [← split_exact]
  obtain ⟨xs,x⟩ := splitWords w
  cases odd <;> simp [build,summary,closed,acc,List.all_eq_true,and_comm,and_left_comm,and_assoc]

#print axioms exact_accept
end FCSegments
