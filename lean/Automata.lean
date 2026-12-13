import Transfer
namespace Machines
open Transfer
variable {A Q P : Type}
structure Table (A : Type) where
  values : List A
  all : ∀ x, x ∈ values
  eq : DecidableEq A

def prod (a : Table Q) (b : Table P) : Table (Q × P) :=
  let _ := a.eq
  let _ := b.eq
  ⟨a.values.flatMap (fun q => b.values.map (fun p => (q,p))),
    fun (q,p) => List.mem_flatMap.mpr ⟨q,a.all _,List.mem_map.mpr ⟨p,b.all _,rfl⟩⟩, inferInstance⟩

def bits [DecidableEq Q] : List Q → List (Q → Bool)
  | [] => [fun _ => false]
  | a::l => (bits l).flatMap fun f => [true,false].map fun b =>
      fun q => if q=a then b else f q

theorem covers [DecidableEq Q] (l : List Q) (g : Q → Bool) :
    ∃ f ∈ bits l, ∀ q ∈ l, f q = g q := by
  induction l with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons a l ih =>
    obtain ⟨f,hf,h⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨f,hf,List.mem_map.mpr ⟨g a,by cases g a <;> simp,rfl⟩⟩,?_⟩
    intro q hq
    split
    · next eq => rw [eq]
    · next ne => exact h q ((List.mem_cons.mp hq).resolve_left ne)

def powers (a : Table Q) : Table (Q → Bool) := by
  let _ := a.eq
  refine ⟨bits a.values,?_,?_⟩
  · intro g
    obtain ⟨f,hf,h⟩ := covers a.values g
    have he : f=g := funext (fun q => h q (a.all q))
    exact he ▸ hf
  · intro f g
    exact decidable_of_iff (a.values.all (fun q => decide (f q = g q)) = true)
      ⟨fun h => funext (fun q => of_decide_eq_true (List.all_eq_true.mp h q (a.all _))),
       fun he => by subst g; simp⟩

structure DFA (A : Type) where
  S : Type
  tab : Table S
  init : S
  step : S → A → S
  out : S → Bool

def acc (d : DFA A) (w : List A) := d.out (w.foldl d.step d.init) = true

def conj (p q : DFA A) : DFA A :=
  ⟨_,prod p.tab q.tab,(p.init,q.init),fun s a => (p.step s.1 a,q.step s.2 a),
    fun s => p.out s.1 && q.out s.2⟩

theorem both (p q : DFA A) (w : List A) : acc (conj p q) w ↔ acc p w ∧ acc q w := by
  have h : ∀ s : p.S × q.S,
    w.foldl (fun z a => (p.step z.1 a,q.step z.2 a)) s =
    (w.foldl p.step s.1,w.foldl q.step s.2) := by
    induction w with
    | nil => intro s; rfl
    | cons a w ih => intro s; exact ih _
  simp only [acc,conj,h,Bool.and_eq_true]

def proj (a : Table A) (p : DFA A) (d : DFA (A × A)) : DFA A :=
  let t := prod p.tab d.tab
  let _ := t.eq
  ⟨_,powers t,fun s => decide (s = (p.init,d.init)),
    fun f x z => t.values.any fun s => f s && a.values.any fun y =>
      decide (z = (p.step s.1 y,d.step s.2 (y,x))),
    fun f => t.values.any fun s => f s && p.out s.1 && d.out s.2⟩

theorem project_aux (a : Table A) (p : DFA A) (d : DFA (A × A))
    (w : List A) (f : p.S × d.S → Bool) :
    (proj a p d).out (w.foldl (proj a p d).step f) = true ↔
    ∃ s : p.S × d.S, f s = true ∧ ∃ y : List A, y.length=w.length ∧
      p.out (y.foldl p.step s.1)=true ∧ d.out ((y.zip w).foldl d.step s.2)=true := by
  let t := prod p.tab d.tab
  let _ := t.eq
  induction w generalizing f with
  | nil =>
    simp only [List.foldl_nil,proj,List.any_eq_true,Bool.and_eq_true]
    constructor
    · rintro ⟨s,_,⟨h1,h2⟩,h3⟩
      exact ⟨s,h1,[],rfl,h2,h3⟩
    · rintro ⟨s,hs,y,hy,h1,h2⟩
      have : y=[] := List.length_eq_zero_iff.mp hy
      subst y
      exact ⟨s,t.all s,⟨hs,h1⟩,h2⟩
  | cons x w ih =>
    rw [List.foldl_cons]
    refine (ih ((proj a p d).step f x)).trans ?_
    simp only [proj,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · rintro ⟨z,⟨s,_,hs,b,_,rfl⟩,y,hl,h1,h2⟩
      exact ⟨s,hs,b::y,by simp [hl],h1,h2⟩
    · rintro ⟨s,hs,y,hl,h1,h2⟩
      cases y with
      | nil => simp at hl
      | cons b y =>
        exact ⟨_,⟨s,t.all s,hs,b,a.all b,rfl⟩,y,by simpa using hl,h1,h2⟩

theorem project (a : Table A) (p : DFA A) (d : DFA (A × A)) (w : List A) :
    acc (proj a p d) w ↔ ∃ y : List A, y.length=w.length ∧ acc p y ∧ acc d (y.zip w) := by
  unfold acc
  rw [project_aux]
  simp [proj]

def compile (a : Table A) (v : DFA A) (d : DFA (A × A)) : Test → DFA A
  | .domain => v
  | .neg x => let p := compile a v d x; { p with out := fun q => !(p.out q) }
  | .both x y => conj (compile a v d x) (compile a v d y)
  | .pred x => proj a (compile a v d x) d

def meaning (v : DFA A) (d : DFA (A × A)) : Test → List A → Prop
  | .domain, x => acc v x
  | .neg p, x => ¬meaning v d p x
  | .both p q, x => meaning v d p x ∧ meaning v d q x
  | .pred p, x => ∃ y : List A, y.length=x.length ∧ meaning v d p y ∧ acc d (y.zip x)

theorem compile_ok (a : Table A) (v : DFA A) (d : DFA (A × A)) (t : Test) (w : List A) :
    acc (compile a v d t) w ↔ meaning v d t w := by
  induction t generalizing w with
  | domain => rfl
  | neg x ih =>
    rw [compile,meaning,← ih]
    simp [acc]
  | both x y ih ik => rw [compile,both,ih,ik,meaning]
  | pred x ih => simp only [compile,project,ih,meaning]
#print axioms compile_ok
end Machines

namespace Machines
open Transfer
variable {A : Type}
theorem success {v : DFA A} {d : DFA (A × A)} {n : Nat} {x y : List A}
    (lx : meaning v d (layerCode n) x) (vy : acc v y)
    (eq : x.length = y.length) (e : acc d (x.zip y)) :
    meaning v d (layerCode (n+1)) y :=
  ⟨vy,x,eq,lx,e⟩

theorem down {v : DFA A} {d : DFA (A × A)} {n : Nat} {x : List A}
    (h : meaning v d (layerCode (n+1)) x) : meaning v d (layerCode n) x := by
  induction n generalizing x with
  | zero => exact h.1
  | succ n ih =>
    obtain ⟨hv,y,he,hl,hd⟩ := h
    exact ⟨hv,y,he,ih hl,hd⟩

theorem no_tie (a : Table A) (v : DFA A) (d : DFA (A × A)) (k : Nat)
    (x y : List A) (hx : acc (compile a v d (colorCode k)) x)
    (hy : acc (compile a v d (colorCode k)) y)
    (vy : acc v y) (eq : x.length=y.length) (e : acc d (x.zip y)) : False := by
  have hs := (compile_ok _ _ _ _ _).mp hx
  have ht := (compile_ok _ _ _ _ _).mp hy
  exact ht.2 (success (n:=k) hs.1 vy eq e)

theorem covers_classes (a : Table A) (v : DFA A) (d : DFA (A × A)) (n : Nat)
    (x : List A) (hv : acc v x) (stop : ¬ meaning v d (layerCode n) x) :
    ∃ k, k<n ∧ acc (compile a v d (colorCode k)) x := by
  induction n with
  | zero => exact False.elim (stop hv)
  | succ n ih =>
    by_cases h : meaning v d (layerCode n) x
    · exact ⟨n,by omega,(compile_ok _ _ _ _ _).mpr ⟨h,stop⟩⟩
    · obtain ⟨k,lt,ha⟩ := ih h
      exact ⟨k,by omega,ha⟩
#print axioms no_tie
#print axioms covers_classes
end Machines
