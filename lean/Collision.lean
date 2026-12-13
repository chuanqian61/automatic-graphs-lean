import Automata
import Fit
namespace Machines
open History Checks
variable {A C : Type}

def padWord (b : A) (code : List (Row C) → List A) (x : Word C) :=
  List.replicate x.pre b ++ code x.data ++ List.replicate x.post b

theorem iter (d : DFA A) (b : A) (q : d.S) (n : Nat) :
    (List.replicate n b).foldl d.step q = it (fun s => d.step s b) n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,ih]
    have he := it_add (fun s => d.step s b) 1 n q
    rw [Nat.add_comm] at he
    exact he.symm

theorem raw_collision {s : C} {R : C → C → Prop}
    (hn : ¬ ∃ t, TerminalAt R s t)
    {size : C → Nat} {b : Nat} (small : size s ≤ b)
    (bound : ∀ x y, R x y → size y ≤ size x + b)
    (blank : A) (code : List (Row C) → List A) (q : DFA A) :
    ∃ x y, Edge s R x y ∧ (∀ r ∈ x.data, fits size b r) ∧
      (∀ r ∈ y.data, fits size b r) ∧
      (padWord blank code x).foldl q.step q.init =
      (padWord blank code y).foldl q.step q.init := by
  let _ := q.tab.eq
  obtain ⟨x,y,e,hx,hy,he⟩ := fitted_collision hn small bound q.tab.values q.tab.all
    (fun z => q.step z blank) (fun data u => (code data).foldl q.step u) q.init
  refine ⟨x,y,e,hx,hy,?_⟩
  simpa only [padWord,List.foldl_append,iter,readState] using he
#print axioms raw_collision
end Machines
