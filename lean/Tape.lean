import Frames
import Collision
namespace Tape
open Frames History
inductive Move where
  | left | stay | right
  deriving Repr, DecidableEq
variable {Q G : Type}
structure Machine (Q G : Type) where
  start : Q
  blank : G
  act : Q → G → Option (Q × G × Move)
structure Config (Q G : Type) where
  leftRev : List G
  q : Q
  head : G
  right : List G

def start (m : Machine Q G) : Config Q G := ⟨[],m.start,m.blank,[]⟩
def width (c : Config Q G) := c.leftRev.length + 1 + c.right.length
def applyMove (m : Machine Q G) (c : Config Q G) (q : Q) (e : G) : Move → Config Q G
 | .stay => ⟨c.leftRev,q,e,c.right⟩
 | .right => match c.right with
   | [] => ⟨e::c.leftRev,q,m.blank,[]⟩
   | b::bs => ⟨e::c.leftRev,q,b,bs⟩
 | .left => match c.leftRev with
   | [] => ⟨[],q,e,c.right⟩
   | b::bs => ⟨bs,q,b,e::c.right⟩

def next (m : Machine Q G) (c : Config Q G) :=
  (m.act c.q c.head).map (fun (q,e,d) => applyMove m c q e d)

-- Word presentation, with the head as a marked letter. The window retains blanks.
def encode (c : Config Q G) : List (G ⊕ (Q × G)) :=
  c.leftRev.reverse.map Sum.inl ++ Sum.inr (c.q,c.head) :: c.right.map Sum.inl

theorem len (c : Config Q G) : (encode c).length = width c := by
  simp [encode,width]; omega

def decodeAux (l : List G) : List (G ⊕ (Q × G)) → Option (Config Q G)
 | [] => none
 | .inl a::w => decodeAux (a::l) w
 | .inr (q,a)::w => some ⟨l,q,a,w.filterMap (fun s => match s with
     | .inl b => some b
     | .inr _ => none)⟩

theorem read_left (r l : List G) (w : List (G ⊕ (Q × G))) :
    decodeAux l (r.map Sum.inl ++ w) = decodeAux (r.reverse ++ l) w := by
  induction r generalizing l with
  | nil => simp
  | cons a r ih => simp [decodeAux,ih]

theorem recover (c : Config Q G) : decodeAux [] (encode c) = some c := by
  cases c with
  | mk l q a r =>
    simp only [encode,read_left,List.reverse_reverse,List.append_nil,decodeAux]
    have h : ((r.map Sum.inl : List (G ⊕ (Q × G))).filterMap
        (fun s => match s with | .inl b => some b | .inr _ => none)) = r := by
      induction r with
      | nil => rfl
      | cons b r ih => simp only [List.map_cons,List.filterMap_cons,ih]
    rw [h]

theorem grow (m : Machine Q G) (x y : Config Q G)
    (h : step (next m) x y) : width y ≤ width x + 1 := by
  unfold step next at h
  cases he : m.act x.q x.head with
  | none => simp [he] at h
  | some v =>
    obtain ⟨q,e,d⟩ := v
    simp only [he,Option.map_some,Option.some.injEq] at h
    change some (applyMove m x q e d) = some y at h
    have heq := Option.some.inj h
    subst y
    cases d <;> cases hl : x.leftRev <;> cases hr : x.right <;>
      simp [width,applyMove,hl,hr] <;> omega

theorem clique_time (m : Machine Q G) (n : Nat) :
    has width (· = start m) (step (next m)) (n+1) ↔
      run (next m) (start m) n ≠ none :=
  simulation width _ _ _

theorem bounded_iff_stop (m : Machine Q G) :
    (∃ k, ∀ n, has width (· = start m) (step (next m)) n → n≤k) ↔
      ∃ n, run (next m) (start m) n = none := halting width _ _

theorem no_regular {A : Type} (m : Machine Q G)
    (h : ∀ n, run (next m) (start m) n ≠ none)
    (blank : A) (code : List (Row (Config Q G)) → List A) (d : Machines.DFA A) :
    ∃ x y, Edge (start m) (step (next m)) x y ∧
      (∀ r ∈ x.data, fits width 1 r) ∧ (∀ r ∈ y.data, fits width 1 r) ∧
      (Machines.padWord blank code x).foldl d.step d.init =
      (Machines.padWord blank code y).foldl d.step d.init := by
  apply Machines.raw_collision _ (show width (start m) ≤ 1 by simp [width,start]) (grow m)
  rintro ⟨t,ht⟩
  exact (noMore (functional _) ht).2 ((operational _ _ _).mpr (h _))

theorem stop_coloring (m : Machine Q G) {n : Nat}
    (h : run (next m) (start m) n = none) :
    ∃ t, ∀ x y, Edge (start m) (step (next m)) x y →
      two (step (next m)) t x ≠ two (step (next m)) t y := by
  obtain ⟨t,ht⟩ := ofGap (x:=start m) (R:=step (next m)) (n:=n)
    (fun hw => (operational _ _ _).mp hw h)
  exact ⟨t,fun _ _ he => proper_two (functional _) he t ht⟩
#print axioms bounded_iff_stop
#print axioms no_regular
#print axioms stop_coloring
end Tape
