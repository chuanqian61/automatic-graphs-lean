import Tape

/- The cell folding map for a two-sided tape: track false represents the
   nonnegative cells i; track true represents the negative cells -(i+1).
   The origin mark is on physical cell 0 and is preserved by every write. -/
namespace FoldedTape

structure Cell (G : Type) where
  pos : G
  neg : G
  origin : Bool

def blank (g : G) : Cell G := ⟨g,g,false⟩
def atOrigin (g : G) : Cell G := ⟨g,g,true⟩
def select (t : Bool) (c : Cell G) : G := if t then c.neg else c.pos
def write (t : Bool) (c : Cell G) (g : G) : Cell G :=
  if t then { c with neg := g } else { c with pos := g }

def coord (t : Bool) (i : Nat) : Int := if t then -((i : Int)+1) else (i : Int)

def navigate (t o : Bool) (d : Tape.Move) : Bool × Tape.Move :=
  match d with
  | .stay => (t,.stay)
  | .left => if t then (true,.right) else if o then (true,.stay) else (false,.left)
  | .right => if !t then (false,.right) else if o then (false,.stay) else (true,.left)

def natMove (d : Tape.Move) (i : Nat) : Nat :=
  match d with
  | .stay => i
  | .left => i-1
  | .right => i+1

def intMove (d : Tape.Move) (i : Int) : Int :=
  match d with
  | .stay => i
  | .left => i-1
  | .right => i+1

theorem navigation_correct (t : Bool) (i : Nat) (d : Tape.Move) :
    let p := navigate t (i == 0) d
    coord p.1 (natMove p.2 i) = intMove d (coord t i) := by
  cases d <;> cases t <;> by_cases h : i = 0 <;>
    simp [navigate,coord,natMove,intMove,h] <;> omega

theorem coordinate_unique (t u : Bool) (i j : Nat) (h : coord t i = coord u j) :
    t = u ∧ i = j := by
  cases t <;> cases u <;> simp [coord] at h ⊢ <;> omega

theorem coordinate_exists (i : Int) : ∃ t j, coord t j = i := by
  cases i with
  | ofNat j => exact ⟨false,j,rfl⟩
  | negSucc j => exact ⟨true,j,by simp [coord]; omega⟩

theorem write_origin (t : Bool) (c : Cell G) (g : G) :
    (write t c g).origin = c.origin := by
  cases t <;> rfl

theorem write_select (t u : Bool) (c : Cell G) (g : G) :
    select u (write t c g) = if u = t then g else select u c := by
  cases t <;> cases u <;> rfl

def get (b : G) (c : Tape.Config Q G) (i : Nat) : G :=
  if i < c.leftRev.length then
    c.leftRev[c.leftRev.length-i-1]?.getD b
  else if i = c.leftRev.length then c.head
  else c.right[i-c.leftRev.length-1]?.getD b

theorem get_head (m : Tape.Machine Q G) (c : Tape.Config Q G) :
    get m.blank c c.leftRev.length = c.head := by simp [get]

theorem position_move (m : Tape.Machine Q G) (c : Tape.Config Q G) (q : Q) (g : G)
    (d : Tape.Move) :
    (Tape.applyMove m c q g d).leftRev.length = natMove d c.leftRev.length := by
  cases d <;> cases h : c.leftRev <;> cases r : c.right <;> simp [Tape.applyMove,natMove,h,r]

theorem get_move (m : Tape.Machine Q G) (c : Tape.Config Q G) (q : Q) (g : G)
    (d : Tape.Move) (i : Nat) :
    get m.blank (Tape.applyMove m c q g d) i =
      if i = c.leftRev.length then g else get m.blank c i := by
  obtain ⟨l,p,a,r⟩ := c
  cases d with
  | stay =>
    simp only [Tape.applyMove,get]
    split <;> split <;> first | rfl | omega
  | left =>
    cases l with
    | nil => by_cases hh : i=0 <;> simp [Tape.applyMove,get,hh]
    | cons x l =>
      simp only [Tape.applyMove,get,List.length_cons]
      by_cases h : i < l.length
      · have h' : i < l.length+1 := by omega
        have j : l.length+1-i-1 = (l.length-i-1)+1 := by omega
        simp [h,h',Nat.ne_of_lt h',j]
      · by_cases eq : i = l.length
        · subst i; simp [show l.length+1-l.length-1=0 by omega, show ¬l.length+1<l.length by omega]
        · by_cases eq' : i = l.length+1
          · subst i; simp [show l.length+1-l.length-1=0 by omega, show ¬l.length+1<l.length by omega]
          · have hi : l.length+1 < i := by omega
            have j : i-l.length-1 = (i-(l.length+1)-1)+1 := by omega
            simp [h,eq,eq',Nat.not_lt_of_ge (Nat.le_of_lt hi),j]
  | right =>
    cases r with
    | nil =>
      simp only [Tape.applyMove,get,List.length_cons]
      by_cases h : i < l.length
      · have h' : i < l.length+1 := by omega
        have j : l.length+1-i-1 = (l.length-i-1)+1 := by omega
        simp [h,h',Nat.ne_of_lt h,j]
      · by_cases eq : i = l.length
        · subst i; simp [show l.length+1-l.length-1=0 by omega, show ¬l.length+1<l.length by omega]
        · have h' : ¬ i < l.length+1 := by omega
          simp [h,h',eq]
    | cons x r =>
      simp only [Tape.applyMove,get,List.length_cons]
      by_cases h : i < l.length
      · have h' : i < l.length+1 := by omega
        have j : l.length+1-i-1 = (l.length-i-1)+1 := by omega
        simp [h,h',Nat.ne_of_lt h,j]
      · by_cases eq : i = l.length
        · subst i; simp [show l.length+1-l.length-1=0 by omega, show ¬l.length+1<l.length by omega]
        · by_cases eq' : i = l.length+1
          · subst i; simp [show l.length+1-l.length-1=0 by omega, show ¬l.length+1<l.length by omega]
          · have hi : l.length+1 < i := by omega
            have j : i-l.length-1 = (i-(l.length+1)-1)+1 := by omega
            simp [h,eq,eq',Nat.not_lt_of_ge (Nat.le_of_lt hi),j]

end FoldedTape

namespace FoldedTape

structure Source (Q G : Type) where
  start : Q
  blank : G
  act : Q → G → Option (Q × G × Tape.Move)

abbrev State (Q : Type) := Unit ⊕ (Q × Bool)

def folded (m : Source Q G) : Tape.Machine (State Q) (Cell G) where
  start := .inl ()
  blank := blank m.blank
  act state c :=
    match state with
    | .inl _ => some (.inr (m.start,false), atOrigin m.blank, .stay)
    | .inr (q,t) =>
      (m.act q (select t c)).map fun (q',g,d) =>
        let p := navigate t c.origin d
        (.inr (q',p.1),write t c g,p.2)

structure ZConfig (Q G : Type) where
  state : Q
  head : Int
  read : Int → G

def expose (m : Source Q G) (q : Q) (t : Bool) (c : Tape.Config (State Q) (Cell G)) :
    ZConfig Q G :=
  ⟨q,coord t c.leftRev.length,
    fun i => match i with
      | .ofNat j => select false (get (blank m.blank) c j)
      | .negSucc j => select true (get (blank m.blank) c j)⟩

def idealStep (m : Source Q G) (z : ZConfig Q G) : Option (ZConfig Q G) :=
  (m.act z.state (z.read z.head)).map fun (q,g,d) =>
    ⟨q,intMove d z.head,fun i => if i = z.head then g else z.read i⟩

def OriginValid (m : Source Q G) (c : Tape.Config (State Q) (Cell G)) : Prop :=
  ∀ i, (get (blank m.blank) c i).origin = (i == 0)

theorem exposed_at_coord (m : Source Q G) (q : Q) (t u : Bool)
    (c : Tape.Config (State Q) (Cell G)) (i : Nat) :
    (expose m q t c).read (coord u i) = select u (get (blank m.blank) c i) := by
  cases u with
  | false => rfl
  | true =>
    have h : coord true i = Int.negSucc i := by simp [coord]; omega
    rw [h]
    rfl

theorem valid_write_move (m : Source Q G) (c : Tape.Config (State Q) (Cell G))
    (hc : OriginValid m c) (q : State Q) (g : Cell G) (d : Tape.Move)
    (h : g.origin = c.head.origin) :
    OriginValid m (Tape.applyMove (folded m) c q g d) := by
  intro i
  have he := get_move (folded m) c q g d i
  change get (blank m.blank) (Tape.applyMove (folded m) c q g d) i =
    if i = c.leftRev.length then g else get (blank m.blank) c i at he
  rw [he]
  split
  · next hix =>
    subst i
    rw [h]
    simpa [get] using hc c.leftRev.length
  · exact hc i

theorem expose_action (m : Source Q G) (c : Tape.Config (State Q) (Cell G))
    (hc : OriginValid m c) (q' : Q) (t : Bool) (g : G) (d : Tape.Move) :
    let nav := navigate t c.head.origin d
    let y := Tape.applyMove (folded m) c (.inr (q',nav.1)) (write t c.head g) nav.2
    expose m q' nav.1 y =
      ⟨q',intMove d (coord t c.leftRev.length),
        fun i => if i = coord t c.leftRev.length then g else (expose m q' t c).read i⟩ := by
  dsimp
  have hh : c.head.origin = (c.leftRev.length == 0) := by
    simpa [get] using hc c.leftRev.length
  generalize he : navigate t c.head.origin d = nav
  let y := Tape.applyMove (folded m) c (.inr (q',nav.1)) (write t c.head g) nav.2
  change expose m q' nav.1 y = _
  have hp : coord nav.1 y.leftRev.length = intMove d (coord t c.leftRev.length) := by
    rw [show y.leftRev.length = natMove nav.2 c.leftRev.length from position_move ..]
    rw [←he,hh]
    exact navigation_correct t c.leftRev.length d
  have hi : ∀ i, (expose m q' nav.1 y).read i =
      if i = coord t c.leftRev.length then g else (expose m q' t c).read i := by
    intro i
    obtain ⟨u,j,rfl⟩ := coordinate_exists i
    rw [exposed_at_coord,exposed_at_coord]
    have hu := get_move (folded m) c (.inr (q',nav.1)) (write t c.head g) nav.2 j
    change get (blank m.blank) y j =
      if j = c.leftRev.length then write t c.head g else get (blank m.blank) c j at hu
    rw [hu]
    by_cases h : j = c.leftRev.length
    · subst j
      simp only [if_pos rfl,write_select]
      by_cases ut : u = t
      · subst u; simp [write_select]
      · have neq : coord u c.leftRev.length ≠ coord t c.leftRev.length :=
          fun e => ut (coordinate_unique _ _ _ _ e).1
        simp [ut,neq,get,write_select]
    · have heq : coord u j ≠ coord t c.leftRev.length := fun e => h (coordinate_unique _ _ _ _ e).2
      rw [if_neg h,if_neg heq]
  have hf := funext hi
  change ZConfig.mk q' (coord nav.1 y.leftRev.length) (expose m q' nav.1 y).read = _
  rw [hp,hf]

end FoldedTape

namespace FoldedTape

def Represents (m : Source Q G) (c : Tape.Config (State Q) (Cell G))
    (z : ZConfig Q G) : Prop :=
  ∃ q t, c.q = .inr (q,t) ∧ OriginValid m c ∧ z = expose m q t c

def OptionRel (r : X → Y → Prop) : Option X → Option Y → Prop
  | some x,some y => r x y
  | none,none => True
  | _,_ => False

theorem step_simulates (m : Source Q G) {c z} (h : Represents m c z) :
    OptionRel (Represents m) (Tape.next (folded m) c) (idealStep m z) := by
  obtain ⟨q,t,hq,hc,rfl⟩ := h
  have hr : (expose m q t c).read (expose m q t c).head = select t c.head := by
    change (expose m q t c).read (coord t c.leftRev.length) = _
    rw [exposed_at_coord]
    simp [get]
  unfold Tape.next idealStep
  rw [hq,hr]
  change OptionRel (Represents m)
    (((m.act q (select t c.head)).map fun (q',g,d) =>
        let nav := navigate t c.head.origin d
        (Sum.inr (q',nav.1),write t c.head g,nav.2)).map
      (fun (p,g,d) => Tape.applyMove (folded m) c p g d)) _
  rw [show (expose m q t c).state = q from rfl]
  cases hm : m.act q (select t c.head) with
  | none => trivial
  | some x =>
    obtain ⟨q',g,d⟩ := x
    simp only [Option.map_some,OptionRel]
    let nav := navigate t c.head.origin d
    let y := Tape.applyMove (folded m) c (.inr (q',nav.1)) (write t c.head g) nav.2
    refine ⟨q',nav.1,?_,?_,?_⟩
    · change y.q = _
      cases hh : nav.2 <;> cases hl : c.leftRev <;> cases hrr : c.right <;>
        simp [y,Tape.applyMove,hh,hl,hrr]
    · exact valid_write_move m c hc _ _ _ (write_origin t c.head g)
    · exact (expose_action m c hc q' t g d).symm

def logicalStart (m : Source Q G) : ZConfig Q G := ⟨m.start,0,fun _ => m.blank⟩
def physicalStart (m : Source Q G) : Tape.Config (State Q) (Cell G) :=
  ⟨[],.inr (m.start,false),atOrigin m.blank,[]⟩

theorem folded_boot (m : Source Q G) :
    Tape.next (folded m) (Tape.start (folded m)) = some (physicalStart m) := rfl

theorem represents_start (m : Source Q G) :
    Represents m (physicalStart m) (logicalStart m) := by
  refine ⟨m.start,false,rfl,?_,?_⟩
  · intro i
    by_cases h : i=0 <;> simp [get,physicalStart,h,atOrigin,blank]
  · have all : ∀ x, (expose m m.start false (physicalStart m)).read x = m.blank := by
      intro x
      obtain ⟨u,i,rfl⟩ := coordinate_exists x
      rw [exposed_at_coord]
      by_cases h : i=0 <;> cases u <;> simp [get,physicalStart,h,select,atOrigin,blank]
    change ZConfig.mk m.start 0 (fun _ => m.blank) =
        ZConfig.mk m.start 0 (expose m m.start false (physicalStart m)).read
    rw [funext all]

theorem runs_simulate (m : Source Q G) (n : Nat) {c z} (h : Represents m c z) :
    OptionRel (Represents m) (Frames.run (Tape.next (folded m)) c n)
      (Frames.run (idealStep m) z n) := by
  induction n generalizing c z with
  | zero => exact h
  | succ n ih =>
    have sr := step_simulates m h
    cases ho : Tape.next (folded m) c <;> cases hi : idealStep m z <;>
      simp [ho,hi,OptionRel] at sr <;> simp [Frames.run,ho,hi,OptionRel]
    exact ih sr

theorem blank_halting_iff_two_sided (m : Source Q G) :
    (∃ n, Frames.run (Tape.next (folded m)) (Tape.start (folded m)) n = none) ↔
      ∃ n, Frames.run (idealStep m) (logicalStart m) n = none := by
  have sim (n : Nat) :
      Frames.run (Tape.next (folded m)) (physicalStart m) n = none ↔
        Frames.run (idealStep m) (logicalStart m) n = none := by
    have hh := runs_simulate m n (represents_start m)
    cases ho : Frames.run (Tape.next (folded m)) (physicalStart m) n <;>
      cases hi : Frames.run (idealStep m) (logicalStart m) n <;>
      simp_all [OptionRel]
  constructor
  · rintro ⟨n,h⟩
    cases n with
    | zero => simp [Frames.run] at h
    | succ n =>
      exact ⟨n,(sim n).mp (by simpa [Frames.run,folded_boot] using h)⟩
  · rintro ⟨n,h⟩
    exact ⟨n+1,by simpa [Frames.run,folded_boot] using (sim n).mpr h⟩

end FoldedTape

namespace FoldedTape
def inputRead (b : G) (input : List G) (n : Nat) (i : Int) : G :=
  if 0 ≤ i ∧ i.toNat < n then input[i.toNat]?.getD b else b

theorem inputRead_write (b : G) (input : List G) (n : Nat) (h : n < input.length) :
    (fun i : Int => if i = (n : Int) then input[n] else inputRead b input n i) =
      inputRead b input (n+1) := by
  funext i
  by_cases eq : i = (n : Int)
  · subst i
    simp [inputRead,List.getElem?_eq_getElem h]
  · have same : (0 ≤ i ∧ i.toNat < n+1) ↔ (0 ≤ i ∧ i.toNat < n) := by omega
    simp only [inputRead,if_neg eq,same]

abbrev InitState (Q : Type) (n : Nat) := Fin (n+1) ⊕ (Fin (n+1) ⊕ Q)

def preload (m : Source Q G) (input : List G) : Source (InitState Q input.length) G where
  start := .inl ⟨0,by omega⟩
  blank := m.blank
  act s c :=
    match s with
    | .inl i =>
      if h : i.val < input.length then
        some (.inl ⟨i.val+1,by omega⟩,input[i.val],.right)
      else some (.inr (.inl i),c,.stay)
    | .inr (.inl i) =>
      if i.val = 0 then some (.inr (.inr m.start),c,.stay)
      else some (.inr (.inl ⟨i.val-1, by have := i.isLt; omega⟩),c,.left)
    | .inr (.inr q) =>
      (m.act q c).map (fun (q,g,d) => (.inr (.inr q),g,d))

def preloadWriting (m : Source Q G) (input : List G) (i : Fin (input.length+1)) :
    ZConfig (InitState Q input.length) G :=
  ⟨.inl i,(i.val : Int),inputRead m.blank input i.val⟩

def preloadReturning (m : Source Q G) (input : List G) (i : Fin (input.length+1)) :
    ZConfig (InitState Q input.length) G :=
  ⟨.inr (.inl i),(i.val : Int),inputRead m.blank input input.length⟩

def preloadMain (input : List G) (c : ZConfig Q G) :
    ZConfig (InitState Q input.length) G :=
  ⟨.inr (.inr c.state),c.head,c.read⟩

def inputStart (m : Source Q G) (input : List G) : ZConfig Q G :=
  ⟨m.start,0,inputRead m.blank input input.length⟩

theorem ideal_preload_writing (m : Source Q G) (input : List G) (i : Fin (input.length+1))
    (h : i.val < input.length) :
    idealStep (preload m input) (preloadWriting m input i) =
      some (preloadWriting m input ⟨i.val+1,by omega⟩) := by
  have ha := inputRead_write m.blank input i.val h
  simp [idealStep,preload,preloadWriting,h,intMove,ha]

theorem ideal_preload_turn (m : Source Q G) (input : List G) :
    idealStep (preload m input) (preloadWriting m input ⟨input.length,by omega⟩) =
      some (preloadReturning m input ⟨input.length,by omega⟩) := by
  simp [idealStep,preload,preloadWriting,preloadReturning,intMove]
  congr
  funext i
  by_cases h : i = (input.length : Int) <;> simp [h]

theorem ideal_preload_returning (m : Source Q G) (input : List G) (i : Fin (input.length+1))
    (h : i.val ≠ 0) :
    idealStep (preload m input) (preloadReturning m input i) =
      some (preloadReturning m input ⟨i.val-1,by have := i.isLt; omega⟩) := by
  have he : (i.val : Int) - 1 = ((i.val-1 : Nat) : Int) := by omega
  simp [idealStep,preload,preloadReturning,h,intMove,he]
  congr
  funext j
  by_cases g : j = (i.val : Int) <;> simp [g]

theorem ideal_preload_enter (m : Source Q G) (input : List G) :
    idealStep (preload m input) (preloadReturning m input ⟨0,by omega⟩) =
      some (preloadMain input (inputStart m input)) := by
  simp [idealStep,preload,preloadReturning,preloadMain,inputStart,intMove]
  congr
  funext j
  by_cases h : j = 0 <;> simp [h]

theorem ideal_preload_main (m : Source Q G) (input : List G) (c : ZConfig Q G) :
    idealStep (preload m input) (preloadMain input c) =
      (idealStep m c).map (preloadMain input) := by
  cases h : m.act c.state (c.read c.head) with
  | none => simp [idealStep,preload,preloadMain,h]
  | some x => obtain ⟨q,g,d⟩ := x; simp [idealStep,preload,preloadMain,h]

end FoldedTape

namespace FoldedTape

theorem run_add (step : X → Option X) (x : X) (i j : Nat) :
    Frames.run step x (i+j) = (Frames.run step x i).bind (fun y => Frames.run step y j) := by
  induction i generalizing x with
  | zero => simp [Frames.run]
  | succ i ih =>
    rw [show i+1+j = (i+j)+1 by omega,Frames.run,Frames.run]
    cases hx : step x with
    | none => rfl
    | some y => simp [ih]

theorem run_preload_writing (m : Source Q G) (input : List G) (k : Nat)
    (i : Fin (input.length+1)) (h : i.val+k ≤ input.length) :
    Frames.run (idealStep (preload m input)) (preloadWriting m input i) k =
      some (preloadWriting m input ⟨i.val+k,by omega⟩) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Frames.run,ideal_preload_writing m input i (by omega)]
    change Frames.run (idealStep (preload m input)) (preloadWriting m input ⟨i.val+1,by omega⟩) k = _
    rw [ih _ (by simp; omega)]
    congr 2
    apply Fin.ext
    simp
    omega

theorem run_preload_returning (m : Source Q G) (input : List G) (k : Nat)
    (i : Fin (input.length+1)) (h : k ≤ i.val) :
    Frames.run (idealStep (preload m input)) (preloadReturning m input i) k =
      some (preloadReturning m input ⟨i.val-k,by have := i.isLt; omega⟩) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [Frames.run,ideal_preload_returning m input i (by omega)]
    change Frames.run (idealStep (preload m input)) (preloadReturning m input ⟨i.val-1,by have := i.isLt; omega⟩) k = _
    rw [ih _ (by simp; omega)]
    congr 2
    apply Fin.ext
    simp
    omega

theorem preload_ready (m : Source Q G) (input : List G) :
    Frames.run (idealStep (preload m input)) (logicalStart (preload m input))
      (input.length+1+input.length+1) = some (preloadMain input (inputStart m input)) := by
  have start : logicalStart (preload m input) = preloadWriting m input ⟨0,by omega⟩ := by
    have hz : inputRead m.blank input 0 = fun _ => m.blank := by
      funext i; simp [inputRead]
    simp [logicalStart,preload,preloadWriting,hz]
  rw [start,run_add,run_add,run_add,run_preload_writing _ _ _ _ (by simp)]
  simp only [Option.some_bind,Nat.zero_add]
  rw [Frames.run,ideal_preload_turn]
  simp only [Option.some_bind,Frames.run]
  rw [run_preload_returning _ _ _ _ (by simp)]
  simp only [Nat.sub_self, Option.some_bind]
  rw [ideal_preload_enter]
  rfl

theorem ideal_preload_runs (m : Source Q G) (input : List G) (c : ZConfig Q G) (n : Nat) :
    Frames.run (idealStep (preload m input)) (preloadMain input c) n =
      (Frames.run (idealStep m) c n).map (preloadMain input) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [Frames.run,Frames.run,ideal_preload_main]
    cases h : idealStep m c with
    | none => rfl
    | some y => exact ih y

theorem blank_halting_iff_input (m : Source Q G) (input : List G) :
    (∃ n, Frames.run (Tape.next (folded (preload m input))) (Tape.start (folded (preload m input))) n = none) ↔
      ∃ n, Frames.run (idealStep m) (inputStart m input) n = none := by
  rw [blank_halting_iff_two_sided]
  let k := input.length+1+input.length+1
  have tailEq (n : Nat) :
      Frames.run (idealStep (preload m input)) (logicalStart (preload m input)) (k+n) =
        (Frames.run (idealStep m) (inputStart m input) n).map (preloadMain input) := by
    rw [run_add,preload_ready]
    exact ideal_preload_runs m input _ n
  constructor
  · rintro ⟨n,h⟩
    have hh := run_add (idealStep (preload m input)) (logicalStart (preload m input)) n k
    rw [h,← Nat.add_comm k n,tailEq n] at hh
    cases he : Frames.run (idealStep m) (inputStart m input) n with
    | none => exact ⟨n,he⟩
    | some y => simp [he] at hh
  · rintro ⟨n,h⟩
    exact ⟨k+n,by simp [tailEq,h]⟩

end FoldedTape
