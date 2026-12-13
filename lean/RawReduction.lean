import RawShort
import FixedBlocks
import TapePatterns
import PredDFA
namespace RawReduction
open History Machines RawHistory RawScanners RawOverlap RawAssembly RawParsing
open RawPositive RawShort FixedBlocks
variable {A : Type}

def functionList [DecidableEq X] (vs : List Y) (default : Y) : List X → List (X → Y)
 | [] => [fun _ => default]
 | x::xs => (functionList vs default xs).flatMap fun f =>
   vs.map (fun v z => if z=x then v else f z)

theorem functionList_covers [DecidableEq X] (vs : List Y) (default : Y)
    (hvs : ∀ v, v ∈ vs) (xs : List X) (f : X → Y) :
    ∃ g ∈ functionList vs default xs, ∀ x ∈ xs, g x = f x := by
  induction xs with
  | nil => exact ⟨fun _ => default,by simp [functionList],by simp⟩
  | cons x xs ih =>
    obtain ⟨g,hg,h⟩ := ih
    refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f x,hvs _,rfl⟩⟩,?_⟩
    intro z hz
    by_cases he : z=x
    · simp [he]
    · exact (if_neg he).trans (h z ((List.mem_cons.mp hz).resolve_left he))

def payloadTable (a : Table A) (b : Nat) : Table (Fin b → Option A) := by
  let opts := tableOpt a
  let idx := tableFin b
  let _ := opts.eq
  let _ := idx.eq
  refine ⟨functionList opts.values none idx.values,?_,?_⟩
  · intro f
    obtain ⟨g,hg,h⟩ := functionList_covers _ _ opts.all idx.values f
    have eq : g=f := funext (fun x => h x (idx.all x))
    simpa only [eq] using hg
  · intro f g
    exact decidable_of_iff (idx.values.all (fun x => decide (f x = g x)) = true)
      ⟨fun h => funext (fun x => of_decide_eq_true (List.all_eq_true.mp h x (idx.all _))),
       fun h => by subst g; simp⟩

def rowAlphabet (a : Table A) (b : Nat) : Table (RowSymbol A b) := by
  let pt := payloadTable a b
  let _ := pt.eq
  refine ⟨[.blank,.start,.stop] ++ pt.values.flatMap (fun p => [.data p false,.data p true]),
    ?_,?_⟩
  · intro w
    cases w with
    | blank => simp
    | start => simp
    | stop => simp
    | data p t =>
      have h : RowSymbol.data p t ∈ pt.values.flatMap (fun q => [.data q false,.data q true]) :=
        List.mem_flatMap.mpr ⟨p,pt.all p,by cases t <;> simp⟩
      exact List.mem_append_right _ h
  · intro x y
    cases x <;> cases y
    case data.data p k p' k' =>
      exact decidable_of_iff (p=p' ∧ k=k') (by simp)
    all_goals first | exact isTrue rfl | exact isFalse (by intro h; cases h)

def allVertices (b : Nat) : DFA (RowSymbol A b) := always true

def combined : List (DFA A) → DFA A
  | [] => always true
  | d::ds => conj d (combined ds)

theorem equalCombined (ds : List (DFA A)) (d : DFA A) (hd : d ∈ ds) (x y : List A)
    (he : x.foldl (combined ds).step (combined ds).init =
      y.foldl (combined ds).step (combined ds).init) :
    acc d x ↔ acc d y := by
  induction ds with
  | nil => simp at hd
  | cons e es ih =>
    have unfolding (w : List A) (s : e.S × (combined es).S) :
        w.foldl (combined (e::es)).step s =
          (w.foldl e.step s.1,w.foldl (combined es).step s.2) := by
      induction w generalizing s with
      | nil => rfl
      | cons a w hw => exact hw _
    rw [show (combined (e::es)).init = (e.init,(combined es).init) from rfl,
      unfolding,unfolding] at he
    rcases List.mem_cons.mp hd with rfl|h
    · unfold acc
      rw [(Prod.mk.inj he).1]
    · exact ih h (Prod.mk.inj he).2

theorem negative_regular [DecidableEq A] {s : List A} (d : DFA (Option A × Option A))
    (hn : ¬ ∃ t, TerminalAt (sourceRelation d) s t)
    (small : s.length ≤ b)
    (bound : ∀ x y, sourceRelation d x y → y.length ≤ x.length+b) :
    ∀ n, ¬ RegularFamily (allVertices b) (symCompiler b s d) n := by
  intro n
  rintro ⟨f,hcover,hind⟩
  let ds := (List.range n).map f
  obtain ⟨x,y,he,hh⟩ := collision_compiled d hn small bound (combined ds)
  have hv (w : List (RowSymbol A b)) : acc (allVertices b) w := rfl
  obtain ⟨i,hi,hx⟩ := hcover x (hv x)
  have hi' : f i ∈ ds := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  exact hind i hi x y (hv x) (hv y) hx ((equalCombined ds (f i) hi' x y hh).mp hx) he

theorem positive_regular [DecidableEq A] {s : List A}
    (d : DFA (Option A × Option A))
    (det : ∀ a b c, sourceRelation d a b → sourceRelation d a c → b=c)
    (f : Nat → DFA A) (hc : ∀ i w, acc (f i) w ↔ TerminalAt (sourceRelation d) w i)
    (t : Nat) (hs : TerminalAt (sourceRelation d) s t) :
    RegularFamily (allVertices b) (symCompiler b s d) 2 := by
  let p := positiveColor b t f
  let colors := fun i => if i=0 then p else negate p
  refine ⟨colors,?_,?_⟩
  · intro x _
    by_cases hp : acc p x
    · exact ⟨0,by decide,by simp [colors,hp]⟩
    · exact ⟨1,by decide,by simpa [colors,negate_ok] using hp⟩
  · intro i hi x y _ _ hx hy he
    have h := positiveColor_compiled d det f hc t hs he
    apply h
    by_cases hn : i=0
    · have hpx : acc p x := by simpa [colors,hn] using hx
      have hpy : acc p y := by simpa [colors,hn] using hy
      exact ⟨fun _ => hpy,fun _ => hpx⟩
    · have hpx : ¬ acc p x := by simpa [colors,hn,negate_ok] using hx
      have hpy : ¬ acc p y := by simpa [colors,hn,negate_ok] using hy
      exact ⟨fun a => (hpx a).elim,fun a => (hpy a).elim⟩

#print axioms negative_regular
#print axioms positive_regular

section TapeInstance
variable {Q G : Type}

def tapeSource (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :=
  sourceRelation (TapePatterns.stepDFA q g m)

theorem source_functional (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    ∀ a b c, tapeSource q g m a b → tapeSource q g m a c → b=c := by
  intro a b c h₁ h₂
  obtain ⟨x,y,hx,rfl,e₁⟩ := (TapePatterns.source_step_iff ..).mp h₁
  obtain ⟨z,u,hz,rfl,e₂⟩ := (TapePatterns.source_step_iff ..).mp h₂
  have he := TapePatterns.encode_config_inj x z (hx.symm.trans hz)
  subst z
  exact congrArg Tape.encode (Option.some.inj (e₁.symm.trans e₂))

theorem source_growth (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    ∀ a b, tapeSource q g m a b → b.length ≤ a.length+1 := by
  intro a b h
  obtain ⟨x,y,rfl,rfl,hs⟩ := (TapePatterns.source_step_iff ..).mp h
  rw [Tape.len,Tape.len]
  exact Tape.grow m x y hs

theorem source_succ (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (x : Tape.Config Q G) (y : List (TapePatterns.Symbol Q G)) :
    tapeSource q g m (Tape.encode x) y ↔
      ∃ z, y=Tape.encode z ∧ Tape.next m x=some z := by
  constructor
  · intro h
    obtain ⟨w,z,e₁,e₂,hn⟩ := (TapePatterns.source_step_iff ..).mp h
    obtain rfl := TapePatterns.encode_config_inj x w e₁
    exact ⟨z,e₂,hn⟩
  · rintro ⟨z,rfl,hn⟩
    exact (TapePatterns.source_step_on_config q g m x z).mpr hn

theorem terminating_iff (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (x : Tape.Config Q G) (t : Nat) :
    TerminalAt (tapeSource q g m) (Tape.encode x) t ↔
      TerminalAt (Frames.step (Tape.next m)) x t := by
  induction t generalizing x with
  | zero =>
    simp only [TerminalAt,source_succ]
    constructor
    · intro hn
      rintro ⟨z,hz⟩
      exact hn ⟨Tape.encode z,z,rfl,hz⟩
    · intro hn
      rintro ⟨y,z,rfl,hz⟩
      exact hn ⟨z,hz⟩
  | succ t ih =>
    simp only [TerminalAt,source_succ]
    constructor
    · rintro ⟨y,⟨z,rfl,hz⟩,hy⟩
      exact ⟨z,hz,(ih z).mp hy⟩
    · rintro ⟨z,hz,hy⟩
      exact ⟨Tape.encode z,⟨z,rfl,hz⟩,(ih z).mpr hy⟩

def tapeAlphabet (q : Table Q) (g : Table G) := rowAlphabet (TapePatterns.symbolAlphabet q g) 1

def tapeCompiler (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    DFA (RowSymbol (TapePatterns.Symbol Q G) 1 × RowSymbol (TapePatterns.Symbol Q G) 1) :=
  let _ := (TapePatterns.symbolAlphabet q g).eq
  symCompiler 1 (Tape.encode (Tape.start m)) (TapePatterns.stepDFA q g m)

def tapeBinary (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : DFA (Bool × Bool) :=
  binaryE (tapeAlphabet q g) (tapeCompiler q g m)

def tapeBinaryVertex (q : Table Q) (g : Table G) : DFA Bool :=
  binaryD (tapeAlphabet q g) (allVertices 1)

def binaryOrdinary (q : Table Q) (g : Table G) : List Bool → Nat :=
  transportColor (tapeAlphabet q g) (ordinaryColor 1) 0

theorem binaryOrdinary_two (q : Table Q) (g : Table G) (w : List Bool) :
    binaryOrdinary q g w < 2 := by
  unfold binaryOrdinary transportColor
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

theorem binaryOrdinary_proper (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    ∀ x y, acc (tapeBinaryVertex q g) x → acc (tapeBinaryVertex q g) y →
      sameLengthEdge (tapeBinary q g m) x y → binaryOrdinary q g x ≠ binaryOrdinary q g y := by
  let _ := (TapePatterns.symbolAlphabet q g).eq
  apply transportColor_correct
  intro x y _ _ he
  exact color_compiled (TapePatterns.stepDFA q g m) he

theorem tape_negative (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (hn : ¬ ∃ t, TerminalAt (Frames.step (Tape.next m)) (Tape.start m) t) :
    ∀ k, ¬ RegularFamily (tapeBinaryVertex q g) (tapeBinary q g m) k := by
  intro k
  rw [tapeBinaryVertex,tapeBinary,binary_regular_family]
  let _ := (TapePatterns.symbolAlphabet q g).eq
  apply negative_regular (s := Tape.encode (Tape.start m))
    (b := 1) (TapePatterns.stepDFA q g m) _ _ (source_growth q g m) k
  · rintro ⟨t,ht⟩
    exact hn ⟨t,(terminating_iff q g m _ t).mp ht⟩
  · simp [Tape.start,Tape.encode]

theorem tape_positive (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (ts : Nat → DFA (TapePatterns.Symbol Q G))
    (hc : ∀ i w, acc (ts i) w ↔ TerminalAt (tapeSource q g m) w i)
    (t : Nat) (ht : TerminalAt (Frames.step (Tape.next m)) (Tape.start m) t) :
    RegularFamily (tapeBinaryVertex q g) (tapeBinary q g m) 2 := by
  rw [tapeBinaryVertex,tapeBinary,binary_regular_family]
  let _ := (TapePatterns.symbolAlphabet q g).eq
  exact positive_regular (TapePatterns.stepDFA q g m) (source_functional q g m) ts hc t
    ((terminating_iff q g m _ t).mpr ht)

#print axioms tape_negative
#print axioms binaryOrdinary_proper
#print axioms tape_positive

def terminalDFA (a : Table A) (d : DFA (Option A × Option A)) : Nat → DFA A
  | 0 => negate (VariablePred.predDFA a (always true) d (always true))
  | i+1 => VariablePred.predDFA a (always true) d (terminalDFA a d i)

theorem terminalDFA_correct (a : Table A) (d : DFA (Option A × Option A)) (i : Nat) (w : List A) :
    acc (terminalDFA a d i) w ↔ TerminalAt (sourceRelation d) w i := by
  induction i generalizing w with
  | zero =>
    rw [terminalDFA,negate_ok,VariablePred.predDFA_ok]
    simp [always,acc,TerminalAt,sourceRelation]
  | succ i ih =>
    simp only [terminalDFA,VariablePred.predDFA_ok,TerminalAt,ih]
    constructor
    · rintro ⟨_,y,hy,hr⟩
      exact ⟨y,hr,hy⟩
    · rintro ⟨y,hr,hy⟩
      exact ⟨rfl,y,hy,hr⟩

def halts (m : Tape.Machine Q G) : Prop :=
  ∃ n, Frames.run (Tape.next m) (Tape.start m) n = none

theorem halts_terminal (m : Tape.Machine Q G) :
    halts m ↔ ∃ t, TerminalAt (Frames.step (Tape.next m)) (Tape.start m) t := by
  constructor
  · rintro ⟨n,hn⟩
    exact ofGap (fun h => (Frames.operational _ _ _).mp h hn)
  · rintro ⟨t,ht⟩
    exact ⟨t+1,Classical.byContradiction (fun h =>
      (noMore (Frames.functional _) ht).2 ((Frames.operational _ _ _).mpr h))⟩

theorem tape_binary_two_of_halts (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (hm : halts m) : RegularFamily (tapeBinaryVertex q g) (tapeBinary q g m) 2 := by
  obtain ⟨t,ht⟩ := (halts_terminal m).mp hm
  exact tape_positive q g m
    (terminalDFA (TapePatterns.symbolAlphabet q g) (TapePatterns.stepDFA q g m))
    (terminalDFA_correct _ _) t ht

theorem tape_binary_no_finite_of_nonhalt (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (hm : ¬ halts m) : ∀ k, ¬ RegularFamily (tapeBinaryVertex q g) (tapeBinary q g m) k :=
  tape_negative q g m (mt (halts_terminal m).mpr hm)

theorem tape_binary_finite_iff (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    halts m ↔ ∃ n, RegularFamily (tapeBinaryVertex q g) (tapeBinary q g m) n := by
  constructor
  · exact fun h => ⟨2,tape_binary_two_of_halts q g m h⟩
  · rintro ⟨n,hn⟩
    apply Classical.byContradiction
    exact fun h => tape_binary_no_finite_of_nonhalt q g m h n hn

inductive Connected (d : DFA (A × A)) : List A → List A → Prop
  | refl (w) : Connected d w w
  | step {x y z} : Connected d x y → sameLengthEdge d y z → Connected d x z

theorem component_length {d : DFA (A × A)} {x y : List A} (h : Connected d x y) :
    y.length=x.length := by
  induction h with
  | refl => rfl
  | step h e ih => exact e.1.symm.trans ih

theorem binary_components_finite (d : DFA (Bool × Bool)) (x : List Bool) :
    ∃ vertices : List (List Bool), ∀ y, Connected d x y → y ∈ vertices := by
  refine ⟨Checks.vectors [false,true] x.length,?_⟩
  intro y hy
  have h := component_length hy
  rw [← h]
  simpa using Checks.vec_mem (p := [false,true]) (l := y) (fun x => x)
    (by intro x; cases x <;> simp)

#print axioms terminalDFA_correct
#print axioms tape_binary_finite_iff
#print axioms binary_components_finite
end TapeInstance

theorem sourceEdge_symm [DecidableEq A] (s : List A) (d : DFA (Option A × Option A))
    (x y : List (RowSymbol A b)) : RawEdge b s d x y ↔ RawEdge b s d y x := by
  rw [rawEdge_iff,rawEdge_iff,or_comm]

theorem binary_tape_symm {Q G : Type} (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    {x y : List Bool} (hx : acc (tapeBinaryVertex q g) x) (hy : acc (tapeBinaryVertex q g) y) :
    sameLengthEdge (tapeBinary q g m) x y ↔ sameLengthEdge (tapeBinary q g m) y x := by
  obtain ⟨x',_,rfl⟩ := (binary_vertex_image ..).mp hx
  obtain ⟨y',_,rfl⟩ := (binary_vertex_image ..).mp hy
  rw [tapeBinary,binaryE,compiled_same_length_edge,compiled_same_length_edge]
  let _ := (TapePatterns.symbolAlphabet q g).eq
  exact sourceEdge_symm _ _ _ _

theorem binary_tape_no_loops {Q G : Type} (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    {x : List Bool} (hx : acc (tapeBinaryVertex q g) x) : ¬ sameLengthEdge (tapeBinary q g m) x x := by
  intro h
  exact binaryOrdinary_proper q g m x x hx hx h rfl

#print axioms binary_tape_symm
#print axioms binary_tape_no_loops
end RawReduction
