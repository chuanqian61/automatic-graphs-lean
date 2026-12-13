import Automata

/- The fixed, explicit convolution automaton in Proposition 5.1 (V0.3).
   This module checks recognition of the synchronized expression, not just
   the mathematical triangle-free and chromatic-number arguments. -/
namespace ShiftRaw
open Machines
abbrev Letter := Bool × Bool
def zz : Letter := (false,false)
def u : Letter := (true,false)
def v : Letter := (true,true)
def w : Letter := (false,true)

inductive Phase where
  | p0 | p1 | p2 | p3 | dead
  deriving DecidableEq
open Phase

def expected : Phase → Option (List Letter)
  | p0 => some [u,v,w]
  | p1 => some [v,w]
  | p2 => some [w]
  | p3 => some []
  | dead => none

def phaseStep : Phase → Letter → Phase
  | p0, (false,false) => p0
  | p1, (false,false) => p1
  | p2, (false,false) => p2
  | p3, (false,false) => p3
  | p0, (true,false) => p1
  | p1, (true,true) => p2
  | p2, (false,true) => p3
  | _, _ => dead

def phaseOut : Phase → Bool
  | p3 => true
  | _ => false

def compiler : DFA Letter :=
  ⟨Phase,⟨[p0,p1,p2,p3,dead],by intro p; cases p <;> simp,inferInstance⟩,
    p0,phaseStep,phaseOut⟩

def marks : List Letter → List Letter := List.filter (· != zz)

theorem recognizes_from (l : List Letter) (s : Phase) :
    phaseOut (l.foldl phaseStep s) = true ↔ expected s = some (marks l) := by
  induction l generalizing s with
  | nil => cases s <;> simp [phaseOut, expected, marks]
  | cons a l ih =>
    rcases a with ⟨a,b⟩
    simp only [List.foldl_cons]
    rw [ih]
    cases s <;> cases a <;> cases b <;>
      simp [phaseStep,expected,marks,zz,u,v,w] <;> first | rfl | omega

theorem recognizes_expression (l : List Letter) :
    acc compiler l ↔ marks l = [u,v,w] := by
  change phaseOut (l.foldl phaseStep p0) = true ↔ _
  rw [recognizes_from]
  simp [expected,eq_comm]

def symCompiler : DFA Letter :=
  ⟨Phase × Phase, prod compiler.tab compiler.tab, (p0,p0),
    fun s a => (phaseStep s.1 a, phaseStep s.2 a.swap),
    fun s => phaseOut s.1 || phaseOut s.2⟩

theorem sym_recognizes_expression (l : List Letter) :
    acc symCompiler l ↔ marks l = [u,v,w] ∨ marks (l.map Prod.swap) = [u,v,w] := by
  have fold : ∀ s : Phase × Phase,
      l.foldl (fun z a => (phaseStep z.1 a,phaseStep z.2 a.swap)) s =
      (l.foldl phaseStep s.1,(l.map Prod.swap).foldl phaseStep s.2) := by
    induction l with
    | nil => intro s; rfl
    | cons a l ih => intro s; exact ih _
  unfold acc symCompiler
  simp only [fold,Bool.or_eq_true]
  exact or_congr (recognizes_expression l) (recognizes_expression _)
end ShiftRaw

namespace ShiftRaw
def zeros (n : Nat) := List.replicate n zz

theorem empty_marks (l : List Letter) (h : marks l = []) :
    l = zeros l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases e : a = zz
    · subst a
      have h' : marks l = [] := by simpa [marks] using h
      simp only [List.length_cons, zeros, List.replicate_succ]
      exact congrArg (List.cons zz) (ih h')
    · simp [marks,e] at h

theorem first_mark (l : List Letter) (a : Letter) (tail : List Letter)
    (h : marks l = a :: tail) :
    ∃ n rest, l = zeros n ++ a :: rest ∧ marks rest = tail := by
  induction l with
  | nil => simp [marks] at h
  | cons b l ih =>
    by_cases e : b = zz
    · subst b
      have h' : marks l = a :: tail := by simpa [marks] using h
      obtain ⟨n, rest, eq, last⟩ := ih h'
      exact ⟨n+1, rest, by rw [eq]; rfl, last⟩
    · have hh : b = a ∧ marks l = tail := by simpa [marks,e] using h
      exact ⟨0, l, by simp [zeros,hh.1], hh.2⟩

def edgeCode (a b c d : Nat) : List Letter :=
  zeros a ++ u :: (zeros b ++ v :: (zeros c ++ w :: zeros d))

theorem directed_raw_language (l : List Letter) :
    Machines.acc compiler l ↔ ∃ a b c d, l = edgeCode a b c d := by
  rw [recognizes_expression]
  constructor
  · intro h
    obtain ⟨a, l1, ha, h1⟩ := first_mark l u [v,w] h
    obtain ⟨b, l2, hb, h2⟩ := first_mark l1 v [w] h1
    obtain ⟨c, l3, hc, h3⟩ := first_mark l2 w [] h2
    exact ⟨a,b,c,l3.length,by simp only [ha,hb,hc,edgeCode]; exact congrArg (fun j => zeros a ++ u :: (zeros b ++ v :: (zeros c ++ w :: j))) (empty_marks l3 h3)⟩
  · rintro ⟨a,b,c,d,rfl⟩
    simp [edgeCode, marks,zeros,List.filter_append,List.filter_replicate,zz,u,v,w]

def pointCode (a b c : Nat) : List Bool :=
  List.replicate a false ++ true :: (List.replicate b false ++ true :: List.replicate c false)

theorem replicateJoin (a b : Nat) (rest : List Bool) :
    List.replicate a false ++ false :: (List.replicate b false ++ rest) =
      List.replicate (a+1+b) false ++ rest := by
  induction a with
  | zero => simp [Nat.add_comm, List.replicate_succ]
  | succ a ih =>
    have nn : a+1+1+b = (a+1+b)+1 := by omega
    simp only [nn,List.replicate_succ,List.cons_append]
    exact congrArg (List.cons false) ih

theorem directed_tracks (a b c d : Nat) :
    (edgeCode a b c d).map Prod.fst = pointCode a b (c+1+d) ∧
    (edgeCode a b c d).map Prod.snd = pointCode (a+1+b) c d := by
  have h := replicateJoin c d []
  simp only [List.append_nil] at h
  simp [edgeCode, pointCode, zeros, u,v,w,zz, List.map_append, List.map_replicate,
    h, replicateJoin]

end ShiftRaw

namespace ShiftRaw
def directed (x y : List Bool) : Prop :=
  x.length = y.length ∧ Machines.acc compiler (x.zip y)

def adjacent (x y : List Bool) : Prop := directed x y ∨ directed y x

theorem directed_decomposition (x y : List Bool) :
    directed x y ↔ ∃ a b c d, x = pointCode a b (c+1+d) ∧ y = pointCode (a+1+b) c d := by
  constructor
  · rintro ⟨h,ha⟩
    obtain ⟨a,b,c,d,hc⟩ := (directed_raw_language (x.zip y)).mp ha
    have hx := List.map_fst_zip (l₁ := x) (l₂ := y) (by omega)
    have hy := List.map_snd_zip (l₁ := x) (l₂ := y) (by omega)
    rw [hc] at hx hy
    obtain ⟨ex,ey⟩ := directed_tracks a b c d
    exact ⟨a,b,c,d,hx.symm.trans ex, hy.symm.trans ey⟩
  · rintro ⟨a,b,c,d,rfl,rfl⟩
    obtain ⟨hx,hy⟩ := directed_tracks a b c d
    rw [← hx, ← hy]
    refine ⟨by simp, ?_⟩
    rw [List.zip_map']
    have h : (fun t : Letter => (t.1,t.2)) = id := by
      funext t
      cases t
      rfl
    rw [h,List.map_id]
    exact (directed_raw_language _).mpr ⟨a,b,c,d,rfl⟩

def offsets : List Bool → Nat × Nat
  | [] => (0,0)
  | false :: l => ((offsets l).1+1,(offsets l).2+1)
  | true :: l => (0,(offsets l).1+1)

theorem offsets_zeros (n : Nat) (l : List Bool) :
    offsets (List.replicate n false ++ l) = ((offsets l).1+n, (offsets l).2+n) := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, offsets, ih, Nat.add_assoc]

theorem offsets_point (a b c : Nat) :
    offsets (pointCode a b c) = (a,a+1+b) := by
  simp [pointCode,offsets_zeros,offsets]
  omega

theorem directed_offsets {x y : List Bool} (h : directed x y) :
    (offsets x).1 < (offsets x).2 ∧ (offsets y).1 < (offsets y).2 ∧
      (offsets x).2 = (offsets y).1 := by
  obtain ⟨a,b,c,d,rfl,rfl⟩ := (directed_decomposition x y).mp h
  simp [offsets_point] <;> omega

theorem adjacent_offsets {x y : List Bool} (h : adjacent x y) :
    (offsets x).1 < (offsets x).2 ∧ (offsets y).1 < (offsets y).2 ∧
    Checks.ShiftAdj (offsets x) (offsets y) := by
  rcases h with h | h
  · obtain ⟨hx,hy,e⟩ := directed_offsets h
    exact ⟨hx,hy,Or.inl e⟩
  · obtain ⟨hy,hx,e⟩ := directed_offsets h
    exact ⟨hx,hy,Or.inr e⟩

theorem triangle_free {x y z : List Bool}
    (xy : adjacent x y) (yz : adjacent y z) (zx : adjacent z x) : False := by
  obtain ⟨hx,hy,exy⟩ := adjacent_offsets xy
  obtain ⟨_,hz,eyz⟩ := adjacent_offsets yz
  exact Checks.shift_triangle_free _ _ _ hx hy hz exy eyz (adjacent_offsets zx).2.2

theorem shift_edge_exists : ∃ x y, adjacent x y := by
  exact ⟨pointCode 0 0 1,pointCode 1 0 0,Or.inl
    ((directed_decomposition _ _).mpr ⟨0,0,0,0,rfl,rfl⟩)⟩

def layerWord (N i j : Nat) := pointCode i (j-i-1) (N-j-1)

theorem layer_edge {N i j k : Nat} (hij : i < j) (hjk : j < k) (hkN : k < N) :
    directed (layerWord N i j) (layerWord N j k) := by
  apply (directed_decomposition _ _).mpr
  refine ⟨i,j-i-1,k-j-1,N-k-1,?_,?_⟩
  · have a : N-j-1 = k-j-1+1+(N-k-1) := by omega
    simp only [layerWord,a]
  · have a : i+1+(j-i-1) = j := by omega
    simp only [layerWord,a]

theorem no_finite_colors {A : Type} (p : List A) (hp : ∀ a, a ∈ p)
    (c : List Bool → A) (proper : ∀ x y, adjacent x y → c x ≠ c y) : False := by
  let N := 2^p.length+1
  have h := Checks.shift_bound p hp N (fun i j => c (layerWord N i j))
    (fun i j k hij hjk hk => proper _ _ (Or.inl (layer_edge hij hjk hk)))
  dsimp [N] at h
  omega

end ShiftRaw

namespace ShiftRaw
open Machines Phase

def vertexStep : Phase → Bool → Phase
  | s, false => s
  | p0, true => p1
  | p1, true => p2
  | _, true => dead

def vertexOut : Phase → Bool
  | p2 => true
  | _ => false

def vertexMachine : DFA Bool := ⟨Phase,compiler.tab,p0,vertexStep,vertexOut⟩

def vExpected : Phase → Option Nat
  | p0 => some 2
  | p1 => some 1
  | p2 => some 0
  | _ => none

def ones : List Bool → Nat
  | [] => 0
  | b :: l => if b then ones l + 1 else ones l

theorem vertex_from (l : List Bool) (s : Phase) :
    vertexOut (l.foldl vertexStep s) = true ↔ vExpected s = some (ones l) := by
  induction l generalizing s with
  | nil => cases s <;> simp [vertexOut, vExpected, ones]
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    cases s <;> cases b <;> simp [vertexStep,vExpected,ones] <;> omega

theorem vertex_recognizes (l : List Bool) : acc vertexMachine l ↔ ones l = 2 := by
  change vertexOut (l.foldl vertexStep p0) = true ↔ _
  rw [vertex_from]
  simp [vExpected,eq_comm]

theorem ones_prefixed (n : Nat) (l : List Bool) :
    ones (List.replicate n false ++ l) = ones l := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.replicate_succ, ones, ih]

theorem point_is_vertex (a b c : Nat) : acc vertexMachine (pointCode a b c) := by
  rw [vertex_recognizes]
  have hz := ones_prefixed c []
  rw [List.append_nil] at hz
  simp [pointCode,ones_prefixed,ones,hz]

theorem edges_on_vertices {x y : List Bool} (h : adjacent x y) :
    acc vertexMachine x ∧ acc vertexMachine y := by
  rcases h with h | h
  · obtain ⟨a,b,c,d,rfl,rfl⟩ := (directed_decomposition x y).mp h
    exact ⟨point_is_vertex ..,point_is_vertex ..⟩
  · obtain ⟨a,b,c,d,rfl,rfl⟩ := (directed_decomposition y x).mp h
    exact ⟨point_is_vertex ..,point_is_vertex ..⟩

theorem no_finite_vertex_colors {A : Type} (p : List A) (hp : ∀ a, a ∈ p)
    (c : {x : List Bool // acc vertexMachine x} → A)
    (proper : ∀ x y, adjacent x.val y.val → c x ≠ c y) : False := by
  classical
  let c' := fun (x : List Bool) => if h : acc vertexMachine x then c ⟨x,h⟩ else c ⟨pointCode 0 0 0,point_is_vertex ..⟩
  apply no_finite_colors p hp c'
  intro x y h
  have hv := edges_on_vertices h
  exact (by simpa [c',hv.1,hv.2] using proper ⟨x,hv.1⟩ ⟨y,hv.2⟩ h)

end ShiftRaw

namespace ShiftRaw
open Machines
theorem zipSwap {A B : Type} (xs : List A) (ys : List B) :
    (xs.zip ys).map Prod.swap = ys.zip xs := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    cases ys with
    | nil => simp
    | cons y ys => simp [ih, Prod.swap]

theorem shiftAccept (x y : List Bool) :
    ShiftRaw.adjacent x y ↔ x.length = y.length ∧ acc ShiftRaw.symCompiler (x.zip y) := by
  unfold ShiftRaw.adjacent ShiftRaw.directed
  rw [ShiftRaw.sym_recognizes_expression,zipSwap,← ShiftRaw.recognizes_expression,
    ← ShiftRaw.recognizes_expression]
  constructor
  · intro h
    rcases h with h | h
    · exact ⟨h.1,Or.inl h.2⟩
    · exact ⟨h.1.symm,Or.inr h.2⟩
  · rintro ⟨e,h|h⟩
    · exact Or.inl ⟨e,h⟩
    · exact Or.inr ⟨e.symm,h⟩

end ShiftRaw
