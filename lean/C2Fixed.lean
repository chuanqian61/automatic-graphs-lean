import SeededReductions

namespace C2Fixed
open Machines FixedBlocks SeededReductions Checks
open History RawReduction RawAssembly RawParsing RawHistory RawScanners RawOverlap RawShort RawPositive
variable {A C Q G : Type}

/-- Original kernel-checked grammar, constant two-letter payload columns.
    A genuinely long run fits even a long seed into every row at once. -/
theorem longUniform [DecidableEq Q] (p : List Q) (hp : ∀ a, a ∈ p) (d : Q → Q) (L : Nat) :
    ∃ a u, a + L + 3 < u ∧ ∀ s, it d a s = it d u s := by
  obtain ⟨i,j,lt,h⟩ := repeatOn (vectors p p.length)
    (fun i => p.map (it d ((L+4)*i))) (fun i => vec_mem _ (fun _ => hp _))
  have hb := Nat.mul_le_mul_left (L+4) (show i+1≤j by omega)
  rw [Nat.mul_succ] at hb
  exact ⟨(L+4)*i,(L+4)*j,by omega,fun s => List.map_inj_left.mp h s (hp s)⟩

theorem width {R : C → C → Prop} {size : C → Nat}
    (bound : ∀ x y, R x y → size y ≤ size x + 1)
    (f : Nat → C) (n : Nat) (h : ∀ i, i<n → R (f i) (f (i+1))) :
    size (f n) ≤ size (f 0) + n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have prev := ih (fun i hi => h i (by omega))
    have next := bound _ _ (h n (by omega))
    omega

theorem fitted_collisionFixed [DecidableEq Q] {s : C} {R : C → C → Prop}
    (hn : ¬ ∃ t, TerminalAt R s t)
    {size : C → Nat}
    (bound : ∀ x y, R x y → size y ≤ size x + 1)
    (p : List Q) (hp : ∀ a, a ∈ p) (d : Q → Q)
    (run : List (Row C) → Q → Q) (q : Q) :
    ∃ x y, Edge s R x y ∧ (∀ r ∈ x.data, fits size 2 r) ∧
      (∀ r ∈ y.data, fits size 2 r) ∧ readState d run q x = readState d run q y := by
  obtain ⟨a,u,lt,eq⟩ := longUniform p hp d (size s)
  let n := u-a-3
  have nu : a+(n+3)=u := by unfold n; omega
  have ha : can R s n := Classical.byContradiction (fun h => hn (ofGap h))
  obtain ⟨f,h0,hf⟩ := toTrace ha
  have hd := sameBody f (n+3) 0 n
  simp only [Nat.zero_add] at hd
  have fit : ∀ r ∈ (⟨f 0,0,n+3⟩ : Row C)::batch f (n+3) 1 n, fits size 2 r := by
    intro r hr
    obtain ⟨j,_,hj,rfl⟩ := memBatch (f:=f) (w:=n+3) (i:=0) (n:=n+1) hr
    refine ⟨by simp; omega,?_⟩
    have w := width bound f j (fun i hi => hf i (by omega))
    rw [h0] at w
    simp only
    unfold n at *
    omega
  refine ⟨_,_, Edge.pack a a ⟨f 0,0,n+3⟩ ⟨f n,n,n+3⟩
    (batch f (n+3) 1 n) (batch f (n+3) 0 n) h0 rfl rfl
    (aligned f _ 0 n (by simpa using hf)),fit,?_,?_⟩
  · rw [hd] at fit
    exact fit
  · simp only [readState,hd,nu,show n+3+a=u by omega]
    rw [eq q,eq]
theorem raw_collisionFixed {s : C} {R : C → C → Prop}
    (hn : ¬ ∃ t, TerminalAt R s t)
    {size : C → Nat}
    (bound : ∀ x y, R x y → size y ≤ size x + 1)
    (blank : A) (code : List (Row C) → List A) (q : DFA A) :
    ∃ x y, Edge s R x y ∧ (∀ r ∈ x.data, fits size 2 r) ∧
      (∀ r ∈ y.data, fits size 2 r) ∧
      (padWord blank code x).foldl q.step q.init =
      (padWord blank code y).foldl q.step q.init := by
  let _ := q.tab.eq
  obtain ⟨x,y,e,hx,hy,he⟩ := fitted_collisionFixed hn bound q.tab.values q.tab.all
    (fun z => q.step z blank) (fun data u => (code data).foldl q.step u) q.init
  refine ⟨x,y,e,hx,hy,?_⟩
  simpa only [padWord,List.foldl_append,iter,readState] using he
theorem collision_on_grammarFixed (e : Encoding A C) {s : C} {R : C → C → Prop}
    (hn : ¬ ∃ t, TerminalAt R s t)
    {size : C → Nat}
    (bound : ∀ x y, R x y → size y ≤ size x + 1)
    (fit_legal : ∀ r, History.fits size 2 r → e.legal r)
    (d : DFA A) :
    ∃ x y : List A, (x.length = y.length ∧ Grammar e s R (List.zip x y)) ∧
      x.foldl d.step d.init = y.foldl d.step d.init := by
  obtain ⟨p,q,hp,ep,eq,he⟩ :=
    raw_collisionFixed hn bound e.blank (List.flatMap e.row) d
  refine ⟨EWord e p,EWord e q,(raw_bridge e s R _ _).mpr ?_,he⟩
  exact ⟨p,q,hp,fun r hr => fit_legal r (ep r hr),
    fun r hr => fit_legal r (eq r hr),rfl,rfl⟩

theorem collision_compiledFixed [DecidableEq A] {s : List A}
    (d : DFA (Option A × Option A))
    (hn : ¬ ∃ t, TerminalAt (sourceRelation d) s t)
    (bound : ∀ x y, sourceRelation d x y → y.length ≤ x.length+1)
    (color : DFA (RowSymbol A 2)) :
    ∃ x y, RawEdge 2 s d x y ∧
      x.foldl color.step color.init = y.foldl color.step color.init := by
  obtain ⟨x,y,⟨hl,hg⟩,he⟩ :=
    collision_on_grammarFixed (concrete 2) hn bound (fun _ h => h) color
  exact ⟨x,y,⟨hl,(either_ok ..).mpr (Or.inl ((directedCompiler_ok s d _).mpr hg))⟩,he⟩

theorem negative_regularFixed [DecidableEq A] {s : List A} (d : DFA (Option A × Option A))
    (hn : ¬ ∃ t, TerminalAt (sourceRelation d) s t)
    (bound : ∀ x y, sourceRelation d x y → y.length ≤ x.length+1) :
    ∀ n, ¬ RegularFamily (allVertices 2) (symCompiler 2 s d) n := by
  intro n
  rintro ⟨f,hcover,hind⟩
  let ds := (List.range n).map f
  obtain ⟨x,y,he,hh⟩ := collision_compiledFixed d hn bound (combined ds)
  have hv (w : List (RowSymbol A 2)) : acc (allVertices 2) w := rfl
  obtain ⟨i,hi,hx⟩ := hcover x (hv x)
  have hi' : f i ∈ ds := List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩
  exact hind i hi x y (hv x) (hv y) hx ((equalCombined ds (f i) hi' x y hh).mp hx) he

def coloredAlphabetFixed (q : Table Q) (g : Table G) :=
  rowAlphabet (TapePatterns.symbolAlphabet q g) 2

def colorVertexFixed (q : Table Q) (g : Table G) : DFA Bool :=
  binaryD (coloredAlphabetFixed q g) (allVertices 2)

def colorBareFixed (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) : DFA (Bool × Bool) :=
  let _ := (TapePatterns.symbolAlphabet q g).eq
  binaryE (coloredAlphabetFixed q g) (symCompiler 2 (Tape.encode s) (TapePatterns.stepDFA q g m))

def colorEdgeFixed (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :=
  NoPadding.rejectPads (colorBareFixed q g m s)

theorem rc_seedFixed (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    regularColor (colorVertexFixed q g) (colorEdgeFixed q g m s) ↔ haltsAt m s := by
  rw [colorEdgeFixed,← ScopeEnd.family_iff,seedTerminates]
  constructor
  · rintro ⟨k,h⟩
    apply Classical.byContradiction
    intro hn
    unfold colorVertexFixed colorBareFixed at h
    rw [binary_regular_family] at h
    let _ := (TapePatterns.symbolAlphabet q g).eq
    refine C2Fixed.negative_regularFixed (s := Tape.encode s) (TapePatterns.stepDFA q g m)
      ?_ (source_growth q g m) k h
    rintro ⟨t,ht⟩
    exact hn ⟨t,(terminating_iff q g m s t).mp ht⟩
  · rintro ⟨t,ht⟩
    refine ⟨2,?_⟩
    unfold colorVertexFixed colorBareFixed
    rw [binary_regular_family]
    let _ := (TapePatterns.symbolAlphabet q g).eq
    exact positive_regular _ (source_functional q g m)
      (terminalDFA (TapePatterns.symbolAlphabet q g) (TapePatterns.stepDFA q g m))
      (terminalDFA_correct _ _) t ((terminating_iff q g m s t).mpr ht)

def seedOrdinaryFixed (q : Table Q) (g : Table G) : List Bool → Nat :=
  transportColor (coloredAlphabetFixed q g) (ordinaryColor 2) 0

theorem seedOrdinaryFixed_two (q : Table Q) (g : Table G) (w : List Bool) :
    seedOrdinaryFixed q g w < 2 := by
  unfold seedOrdinaryFixed transportColor
  split
  · exact Nat.mod_lt _ (by decide)
  · decide

def seedTwoColorFixed (q : Table Q) (g : Table G) (w : List Bool) : Fin 2 :=
  ⟨seedOrdinaryFixed q g w,seedOrdinaryFixed_two q g w⟩

theorem rc_seedFixed_promised (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    properColor (colorVertexFixed q g) (colorEdgeFixed q g m s) (seedTwoColorFixed q g) := by
  intro x y hx hy he hn
  have h := congrArg Fin.val hn
  change seedOrdinaryFixed q g x = seedOrdinaryFixed q g y at h
  let _ := (TapePatterns.symbolAlphabet q g).eq
  have hp : ∀ x y, acc (allVertices 2) x → acc (allVertices 2) y →
      sameLengthEdge (symCompiler 2 (Tape.encode s) (TapePatterns.stepDFA q g m)) x y →
      ordinaryColor 2 x ≠ ordinaryColor 2 y := by
    intro x y _ _ hx
    exact color_compiled (TapePatterns.stepDFA q g m) hx
  exact (transportColor_correct _ _ _ _ _ hp) x y hx hy ((NoPadding.padded_accept ..).mp he) h


#print axioms rc_seedFixed
#print axioms rc_seedFixed_promised
end C2Fixed
