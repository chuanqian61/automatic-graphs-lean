import GapColors
import DegreePalette
namespace Gap
open Machines DegreePalette
variable {A : Type}

def index [DecidableEq A] : List A → List A → Nat
  | x::xs,y::ys => if x=y then (index xs ys).succ else 0
  | _,_ => 0

theorem index_eq [DecidableEq A] (u s t : List A) (h : s.head? ≠ t.head?) :
    index (u++s) (u++t) = u.length := by
  induction u with
  | nil => cases s <;> cases t <;> simp_all [index]
  | cons x u ih => simp [index,ih]

theorem degree_k [DecidableEq A] (v : DFA A) (e : DFA (PadPair A)) (d : Nat)
    (hd : Degree v e d) : WithinK v e d := by
  intro x
  by_cases vx : acc v x
  · obtain ⟨l,b,all⟩ := hd x vx
    refine ⟨l.map (index x),by simpa using b,?_⟩
    rintro i ⟨u,s,t,rfl,rfl,diff,_,vy,exy⟩
    exact List.mem_map.mpr ⟨u++t,all _ vy exy,index_eq u s t diff⟩
  · exact ⟨[],Nat.zero_le _,fun _ ⟨_,_,_,_,_,_,v',_⟩ => False.elim (vx v')⟩

def colors (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (d : Nat) :=
  compact a v e d ((graphMark a (within v e)).classes a)

/-- An actual (d+1)-list with verifier acceptance and nonoverlap, even for unequal lengths. -/
theorem degree_colors (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (d : Nat)
    (hs : Simple v e) (hd : Degree v e d) :
    (colors a v e d).length = d+1 ∧ coverValid a v e (colors a v e d) = true ∧
    Exclusive v (greedy a v e ((graphMark a (within v e)).classes a)) := by
  let _ := a.eq
  exact compact_ok a v e d hd (fun x y vx vy h => (hs x y vx vy h).2)
    _ (bounded_colors a v e hs d (degree_k v e d hd))

#print axioms decide_bounded
#print axioms numeric_bound
#print axioms bounded_reg
#print axioms degree_colors
end Gap
