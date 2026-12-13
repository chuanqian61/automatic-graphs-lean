import RevHalt
import RawGrammar
import RawShort
namespace RevTests
open History Machines RawScanners RawDegree RevTape RawGrammar RawAssembly RawPositive
variable {Q G : Type}

abbrev A (Q G : Type) := DFA (Symbol Q G)

theorem row_inj {x y : R Q G} (hx : good x) (hy : good y) (he : row x=row y) : x=y := by
  have h := readRow_ok x hx []
  rw [he,readRow_ok y hy] at h
  exact (Prod.mk.inj (Option.some.inj h)).1.symm

def projectF (a : Table (Symbol Q G)) (p : A Q G) (j : M Q G) :=
  proj a p (preMap j Prod.swap)

theorem projectF_ok (a : Table (Symbol Q G)) (p : A Q G) (j : M Q G) (w : Text Q G) :
    acc (projectF a p j) w ↔ ∃ v, acc p v ∧ runs j w v := by
  rw [projectF,project]
  simp only [preMap_ok,map_zip_swap,runs_zip]
  constructor
  · rintro ⟨v,h,hp,hj⟩;exact ⟨v,hp,h.symm,hj⟩
  · rintro ⟨v,hp,h,hj⟩;exact ⟨v,h.symm,hp,hj⟩

def initials (a : Table (Symbol Q G)) (i : M Q G) := projectF a (always true) i
def finals (a : Table (Symbol Q G)) (f : M Q G) := proj a (always true) f
def tests (a : Table (Symbol Q G)) (i j : M Q G) : Nat → A Q G
  | 0 => initials a i
  | k+1 => projectF a (tests a i j k) j

theorem tests_ok (a : Table (Symbol Q G)) {i j : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (k : Nat) (w : Text Q G) :
    acc (tests a i j k) w ↔ ∃ u, hit m s k u ∧ w=row u := by
  induction k generalizing w with
  | zero =>
    rw [tests,initials,projectF_ok]
    constructor
    · rintro ⟨v,_,h⟩
      obtain ⟨u,hu,rfl,_⟩ := (hi _ _).mp h
      exact ⟨u,⟨u,hu,.nil _⟩,rfl⟩
    · rintro ⟨u,⟨b,hb,h⟩,rfl⟩
      cases h
      exact ⟨_,rfl,(hi _ _).mpr ⟨_,hb,rfl,rfl⟩⟩
  | succ k ih =>
    rw [tests,projectF_ok]
    constructor
    · rintro ⟨v,hv,h⟩
      obtain ⟨x,y,hy,rfl,rfl⟩ := (hj _ _).mp h
      obtain ⟨u,⟨b,hb,t⟩,he⟩ := (ih _).mp hv
      have g : good y := by obtain ⟨n,h,_,ht,hs,hf,_⟩ := hy; exact ⟨n,h,hf,by omega⟩
      have gu : good u := by
        cases k with
        | zero => cases t;exact liveI _ _ hb
        | succ k =>
          obtain ⟨_,_,n,h₁,h₂,_,hu,_,hf,_⟩ := t.ends
          exact ⟨n,h₂.trans h₁,hf,hu⟩
      obtain rfl := row_inj g gu he
      exact ⟨x,⟨b,hb,t.snoc hy⟩,rfl⟩
    · rintro ⟨u,⟨b,hb,h⟩,rfl⟩
      obtain ⟨y,hy,hj'⟩ := h.ends
      exact ⟨_,(ih _).mpr ⟨y,⟨b,hb,hy⟩,rfl⟩,(hj _ _).mpr ⟨u,y,hj',rfl,rfl⟩⟩

theorem tests_row (a : Table (Symbol Q G)) {i j : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (k : Nat) (x : R Q G)
    (g : good x) : acc (tests a i j k) (row x) ↔ hit m s k x := by
  rw [tests_ok a hi hj]
  constructor
  · rintro ⟨u,⟨b,hb,t⟩,he⟩
    have gu : good u := by
      cases k with
      | zero => cases t;exact liveI _ _ hb
      | succ k =>
        obtain ⟨_,_,n,h₁,h₂,_,hu,_,hf,_⟩ := t.ends
        exact ⟨n,h₂.trans h₁,hf,hu⟩
    exact (row_inj g gu he).symm ▸ (show hit m s k u from ⟨b,hb,t⟩)
  · intro h;exact ⟨x,h,rfl⟩

theorem finals_row (a : Table (Symbol Q G)) {f : M Q G} {s : Tape.Config Q G}
    (hf : Final s f) (x : R Q G) (g : good x) : acc (finals a f) (row x) ↔ Z s x := by
  rw [finals,project]
  constructor
  · rintro ⟨v,hv,_,h⟩
    obtain ⟨u,hu,_,he⟩ := (hf v _).mp ((runs_zip f _ _).mpr ⟨hv,h⟩)
    exact (row_inj g (liveZ _ _ hu) he).symm ▸ hu
  · intro h
    obtain ⟨he,hf'⟩ := (runs_zip f _ _).mp ((hf _ _).mpr ⟨x,h,rfl,rfl⟩)
    exact ⟨_,he,rfl,hf'⟩

def firstStep (p q : A Q G) (z : Bool × p.S × q.S) (a : Symbol Q G) :=
  let (d,x,y) := z
  if d then (true,x,q.step y a) else
    match a with
    | .blank => (false,x,y)
    | .stop => (true,p.step x a,y)
    | _ => (false,p.step x a,y)

def headTest (p q : A Q G) : A Q G :=
  ⟨_,prod Machines.boolTable (prod p.tab q.tab),(false,p.init,q.init),firstStep p q,
    fun z => z.1 && p.out z.2.1 && q.out z.2.2⟩

theorem head_on (p q : A Q G) (pre : Nat) (r : R Q G) (w : Text Q G) :
    acc (headTest p q) (List.replicate pre .blank ++ row r ++ w) ↔ acc p (row r) ∧ acc q w := by
  have hp : (List.replicate pre .blank).foldl (firstStep p q) (false,p.init,q.init) =
      (false,p.init,q.init) := by
    induction pre with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ,List.foldl_cons];exact ih
  have hc (x : p.S) (cs : List (Column Q G)) :
      (cs.map Symbol.data).foldl (firstStep p q) (false,x,q.init) =
        (false,(cs.map Symbol.data).foldl p.step x,q.init) := by
    induction cs generalizing x with
    | nil => rfl
    | cons c cs ih => exact ih (p.step x (.data c))
  have hr : (row r).foldl (firstStep p q) (false,p.init,q.init) =
      (true,(row r).foldl p.step p.init,q.init) := by
    simp only [RawDegree.row,List.cons_append,List.foldl_cons]
    change ((cols r).map Symbol.data ++ [Symbol.stop]).foldl (firstStep p q)
      (false,p.step p.init (.head r.payload.1),q.init) = _
    rw [List.foldl_append,hc,List.foldl_append];rfl
  have hw (x : p.S) (y : q.S) :
      w.foldl (firstStep p q) (true,x,y)=(true,x,w.foldl q.step y) := by
    induction w generalizing y with
    | nil => rfl
    | cons a w ih => exact ih (q.step y a)
  simp only [acc,headTest,List.foldl_append,hp,hr,hw,Bool.true_and,Bool.and_eq_true]

def more : Nat → A Q G
  | 0 => always true
  | n+1 => headTest (always true) (more n)

def raw (pre : Nat) (xs : List (R Q G)) (post : Nat) :=
  List.replicate pre Symbol.blank ++ xs.flatMap row ++ List.replicate post Symbol.blank

theorem raw_cons (pre : Nat) (r : R Q G) (xs : List (R Q G)) (post : Nat) :
    raw pre (r::xs) post = List.replicate pre Symbol.blank ++ row r ++ raw 0 xs post := by
  simp [raw]

theorem more_on (n pre : Nat) (xs : List (R Q G)) (post : Nat) :
    acc (more n) (raw pre xs post) ↔ n ≤ xs.length := by
  induction n generalizing pre xs with
  | zero => exact iff_of_true rfl (Nat.zero_le _)
  | succ n ih =>
    cases xs with
    | nil =>
      have blank (p q : A Q G) (k : Nat) :
          (List.replicate k Symbol.blank).foldl (firstStep p q) (false,p.init,q.init) =
          (false,p.init,q.init) := by
        induction k with
        | zero => rfl
        | succ k ih => rw [List.replicate_succ,List.foldl_cons];exact ih
      simp [raw,more,headTest,acc,List.foldl_append,blank]
    | cons x xs =>
      rw [raw_cons,more,head_on,ih]
      simp [always,acc]

def parityTest (ds : Nat → A Q G) : Nat → Nat → A Q G
  | 0,_ => always false
  | k+1,i => headTest (ds i) (negate (parityTest ds k (i+1)))

theorem parity_on (a : Table (Symbol Q G)) {i j : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t)
    (k l pre : Nat) (xs : List (R Q G)) (post : Nat)
    (h : 2*t+4 < l+k) (hl : k ≤ xs.length) (hg : ∀ x ∈ xs, good x) :
    acc (parityTest (tests a i j) k l) (raw pre xs post) ↔ hits m s l xs % 2 = 1 := by
  induction k generalizing l pre xs with
  | zero =>
    have he : hits m s l xs=0 := by
      cases xs with
      | nil => rfl
      | cons x xs =>
        have hn : ¬hit m s l x := by
          rintro ⟨_,h',w⟩;have := stop_bound _ _ _ ht h' w;omega
        simp [hits,hn]
    simp [he,parityTest,always,acc]
  | succ k ih =>
    cases xs with
    | nil => simp at hl
    | cons x xs =>
      rw [parityTest,raw_cons,head_on,tests_row a hi hj _ _ (hg _ List.mem_cons_self),negate_ok,
        ih (l+1) 0 xs (by omega) (by simp at hl;omega) (fun _ hy => hg _ (List.mem_cons_of_mem _ hy))]
      by_cases hp : hit m s l x
      · simp only [hits,if_pos hp,hp,if_true,true_and]; omega
      · simp [hits,hp]

#print axioms tests_ok
#print axioms finals_row
#print axioms parity_on
end RevTests
