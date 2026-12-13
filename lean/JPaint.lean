import JCat
import StrongC2
namespace JPaint
open Machines History RawDegree LinearDegree FixedBlocks PrimDFA RawReduction
open A07Standard JReduction PrimWire WireC2 WireInput JRealized
variable {Q G : Type}
set_option maxHeartbeats 1000000
abbrev Reg := Nat × Nat × Nat × Nat × Nat


/-- Register contents: accumulated true width + leading blanks; number of
    fallback widths; completed rows; data count; unary clock weight. -/
def act (z : Reg) (tag : Nat) : Reg :=
  let (a,r,i,m,t) := z
  if tag = 0 then (if i=0 then a+1 else a,r,i,m,t)
  else if tag = 1 then
    (if t=i then a+(m+2) else a, if t=i then r else r+1,i+1,0,0)
  else if tag=2 then z
  else (a,r,i,m+1,if tag=3 then t+1 else t)

def tag : Symbol Q G → Nat
  | .blank => 0
  | .stop => 1
  | .head _ => 2
  | .data (_,_,_,true) => 3
  | .data (_,_,_,false) => 4

def step (z : Reg) (x : Symbol Q G) : Reg := act z (tag x)
def finish (z : Reg) :=
  let (a,r,i,_,_) := z
  ((a+r*(i+1))/(i+1))%2

theorem runData (x : RevTape.R Q G) (js : List Nat) (a r i m t : Nat) :
    ((js.map (RawDegree.col x)).map Symbol.data).foldl step (a,r,i,m,t) =
    (a,r,i,m+js.length,t+(js.map (fun j => decide (j<x.tick))).count true) := by
  induction js generalizing m t with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.map_cons,List.foldl_cons]
    by_cases h : j<x.tick
    · rw [show step (a,r,i,m,t) (.data (RawDegree.col x j)) = (a,r,i,m+1,t+1)
        by simp [step,RawDegree.col,tag,act,h],ih]
      simp [h,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    · rw [show step (a,r,i,m,t) (.data (RawDegree.col x j)) = (a,r,i,m+1,t)
        by simp [step,RawDegree.col,tag,act,h],ih]
      simp [h,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem runRow (x : RevTape.R Q G) (hx : good x) (a r i : Nat) :
    (row x).foldl step (a,r,i,0,0) =
      (if x.tick=i then a+x.size else a, if x.tick=i then r else r+1,i+1,0,0) := by
  obtain ⟨n,hs,_,ht⟩ := hx
  rw [RawDegree.row,List.foldl_append,List.foldl_cons,List.foldl_nil,List.foldl_cons]
  rw [show step (Q:=Q) (G:=G) (a,r,i,0,0) (.head x.payload.1) = (a,r,i,0,0) by rfl]
  rw [RawDegree.cols,runData,RawDegree.unary _ _ (by omega)]
  simp [step,act,tag,Nat.sub_add_cancel (show 2 ≤ x.size by omega)]

theorem runRows (xs : List (RevTape.R Q G)) (hx : ∀ x ∈ xs, good x)
    (a r i d : Nat) :
    ∃ a' r', (xs.flatMap row).foldl step (a,r,i,0,0) =
      (a',r',i+xs.length,0,0) ∧ a'+r'*d=a+r*d+total d i xs := by
  induction xs generalizing a r i with
  | nil => exact ⟨a,r,rfl,rfl⟩
  | cons x xs ih =>
    rw [List.flatMap_cons,List.foldl_append,runRow x (hx x List.mem_cons_self)]
    obtain ⟨a',r',hr,he⟩ := ih (fun y hy => hx y (List.mem_cons_of_mem _ hy))
      (if x.tick=i then a+x.size else a) (if x.tick=i then r else r+1) (i+1)
    refine ⟨a',r',by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hr,?_⟩
    rw [he,total,weight]
    split
    · omega
    · rw [Nat.add_mul,Nat.one_mul]; omega

theorem preBlank (n a : Nat) :
    (List.replicate n Symbol.blank).foldl (step (Q:=Q) (G:=G)) (a,0,0,0,0) = (a+n,0,0,0,0) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,show step (Q:=Q) (G:=G) (a,0,0,0,0) .blank = (a+1,0,0,0,0) by rfl,ih]
    simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem postBlank (n a r i : Nat) (hi : i ≠ 0) :
    (List.replicate n Symbol.blank).foldl (step (Q:=Q) (G:=G)) (a,r,i,0,0) = (a,r,i,0,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    rw [show step (Q:=Q) (G:=G) (a,r,i,0,0) .blank = (a,r,i,0,0) by simp [step,act,tag,hi]]
    exact ih

def zero : Reg := (0,0,0,0,0)
def paintRaw (w : List (Symbol Q G)) := finish (w.foldl step zero)

theorem paint_valid (w : Layout Q G) (hn : w.data ≠ [])
    (h : ∀ x ∈ w.data, good x) :
    paintRaw (RawDegree.encode w) = color w := by
  change finish ((List.replicate w.pre Symbol.blank ++ w.data.flatMap row ++
      List.replicate w.post Symbol.blank).foldl step (0,0,0,0,0)) = _
  obtain ⟨a,r,hr,he⟩ := runRows w.data h w.pre 0 0 (w.data.length+1)
  rw [List.foldl_append,List.foldl_append,preBlank,Nat.zero_add,hr,Nat.zero_add,postBlank _ _ _ _ (by simpa using hn)]
  simp only [finish,color,he,Nat.zero_mul,Nat.add_zero]

theorem paint_proper {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y : Text Q G}
    (h : edge m s x y) : paintRaw x ≠ paintRaw y := by
  have aux {x y : Text Q G} : arc m s x y → paintRaw x ≠ paintRaw y := by
    rintro ⟨p,q,hp,rfl,rfl⟩
    obtain ⟨⟨hn,hg⟩,⟨hn',hg'⟩⟩ := liveArc hp
    rw [paint_valid p hn hg,paint_valid q hn' hg']
    exact ordinaryTwo hp
  exact h.elim aux (fun e => (aux e).symm)

theorem act_prim : Primrec₂ act := by
  let T := Reg × Nat
  have ha : Primrec (fun x : T => x.1.1) := Primrec.fst.comp Primrec.fst
  have hr : Primrec (fun x : T => x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hi : Primrec (fun x : T => x.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hz : Primrec (fun x : T => x.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hm := Primrec.fst.comp hz
  have ht := Primrec.snd.comp hz
  have hu := Primrec.eq.comp ht hi
  have hw := Primrec.nat_add.comp ha (Primrec.nat_add.comp hm (Primrec.const 2))
  let z : Primrec (fun _ : T => (0 : Nat)) := Primrec.const _
  have h₀ := (Primrec.ite (Primrec.eq.comp hi z) (Primrec.succ.comp ha) ha).pair
    (hr.pair (hi.pair (hm.pair ht)))
  have h₁ := (Primrec.ite hu hw ha).pair ((Primrec.ite hu hr (Primrec.succ.comp hr)).pair
    ((Primrec.succ.comp hi).pair (z.pair z)))
  have hc (j : Nat) := Primrec.eq.comp (α:=T) Primrec.snd (Primrec.const j)
  have h₂ := ha.pair (hr.pair (hi.pair ((Primrec.succ.comp hm).pair
    (Primrec.ite (hc 3) (Primrec.succ.comp ht) ht))))
  exact (Primrec.ite (hc 0) h₀ (Primrec.ite (hc 1) h₁
    (Primrec.ite (hc 2) Primrec.fst h₂))).to₂

theorem finish_prim : Primrec finish := by
  have ha : Primrec (fun x : Reg => x.1) := Primrec.fst
  have hr : Primrec (fun x : Reg => x.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun x : Reg => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hd := Primrec.nat_add.comp hi (Primrec.const 1)
  exact Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.nat_add.comp ha
    (Primrec.nat_mul.comp hr hd)) hd) (Primrec.const 2)

def binaryPaint (v : Table (Symbol Q G)) (x : List Bool) : Nat :=
  finish (PrimFeed.read v binaryAlphabet (binaryCode v) step zero x)

theorem binaryPaint_prim (v : Table (Symbol Q G)) : Primrec (binaryPaint v) := by
  letI : Primcodable (Symbol Q G) := primTable v
  letI : Fintype (Symbol Q G) := finiteTable v
  have ht : Primrec₂ (step (Q:=Q) (G:=G)) :=
    (act_prim.comp Primrec.fst ((Primrec.dom_fintype tag).comp Primrec.snd)).to₂
  exact finish_prim.comp (PrimFeed.read_prim _ _ _ step zero ht)

def col (v : Table (Symbol Q G)) (x : List Bool) : Fin 2 :=
  ⟨binaryPaint v x,Nat.mod_lt _ (by decide)⟩

theorem paint_proper_binary (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (s : Tape.Config Q G) :
    properColor (V q g) (NoPadding.rejectPads (E q g m s)) (col (RawClock.alphabet q g)) := by
  intro x y hx hy he hxy
  obtain ⟨x',_,rfl⟩ := (binary_vertex_image ..).mp hx
  obtain ⟨y',_,rfl⟩ := (binary_vertex_image ..).mp hy
  have hpaint := congrArg Fin.val hxy
  simp only [col,binaryPaint,PrimFeed.read_encoded] at hpaint
  apply paint_proper (s:=s) (m:=m) (x:=x') (y:=y') _ hpaint
  exact (JCompiler.compiler_ok q g m s _ _).mp ((compiled_same_length_edge ..).mp
    ((NoPadding.padded_accept ..).mp he))
#print axioms binaryPaint_prim
#print axioms paint_proper_binary

def joint (p : Nat → Prop) :=
  ∃ (v : DFA Bool) (f : Nat → Flat) (c : List Bool → Fin 2) (d : Nat),
    d>0 ∧ Primrec f ∧ Primrec (fun x => (c x).val) ∧ ∀ n,
    StrongC2.Outputs v (f n) c (p n) ∧ parsedBound (graphId v (f n)) d (p n)

theorem derived (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Nat → Tape.Config Q G)
    (f : Nat → Flat) (hf : Primrec f) (he : ∀ n, extracted (V q g) (E q g m (s n)) (f n)) :
    joint (fun b => ∃ n, Frames.run (Tape.next m) (s b) n=none) := by
  let a := RawClock.alphabet q g
  let c := col a
  refine ⟨V q g,f,c,_,(binaryCode a).pos,hf,binaryPaint_prim a,?_⟩
  intro b
  have hn : ∃ w, acc (V q g) w :=
    ⟨_,(binary_vertex_image a (universal _) _).mpr ⟨[],rfl,rfl⟩⟩
  obtain ⟨hp,hr,hs⟩ := WireC2.transport _ _ _ hn (he b) c
    (paint_proper_binary q g m (s b)) (simple q g m (s b))
  have h := (binary_iff q g m (s b)).symm.trans (ScopeEnd.family_iff ..)
  exact ⟨⟨hp,StrongC2.exactRS _ _ _ (he b) (simple q g m (s b)),
    fun ht => StrongC2.two_of_family _ _ _ (he b) (positive q g m (s b) ht),
    h.trans hr.symm,h.trans hs.symm⟩,parsed_ok q g m (s b) _ (he b)⟩

theorem actual_linear : joint halts := by
  obtain ⟨Q,hQ,S,hs⟩ := FixedSource.calibrated
  letI := hQ
  let q := fixedState (witnessTable Q)
  let g := NativeInput.finiteCell (witnessTable TapeAlphabet)
  let a := RawClock.alphabet q g
  let m := FoldedTape.folded S
  obtain ⟨f,hf,he⟩ := toBinary a (V q g) (directed S a (JCompiler.scanner q g m))
  exact (funext (fun b => propext (hs b))) ▸ derived q g m (FixedSource.seed S) f hf he

theorem every_RE (p : Nat → Prop) (hp : REPred p) :
    ∃ (v : DFA Bool) (f : Nat → Flat) (c : List Bool → Fin 2) (d : Nat),
      d>0 ∧ Computable f ∧ Primrec (fun x => (c x).val) ∧ ∀ n,
      StrongC2.Outputs v (f n) c (p n) ∧ parsedBound (graphId v (f n)) d (p n) := by
  obtain ⟨g,hg,he⟩ := fixedInput_manyOne hp
  obtain ⟨v,f,c,d,hd,hf,hc,h⟩ := actual_linear
  exact ⟨v,f ∘ g,c,d,hd,hf.to_comp.comp hg,hc,fun n => (propext (he n)).symm ▸ h (g n)⟩

#print axioms actual_linear
#print axioms every_RE
end JPaint
