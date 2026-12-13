import PrimFeed
import C2Fixed
namespace PrimPaint
open Machines History RawHistory RawOverlap RawAssembly RawReduction C2Fixed FixedBlocks C2Fixed
open PrimDFA
variable {A : Type}
set_option maxHeartbeats 900000

abbrev Reg := Nat × Nat × Nat × Nat × Nat
abbrev Sym (A : Type) := RawHistory.RowSymbol A 2

/-- Register contents: accumulated true width + leading blanks; number of
    fallback widths; completed rows; data count; unary clock weight. -/
def act (z : Reg) (tag : Nat) : Reg :=
  let (a,r,i,m,t) := z
  if tag = 0 then (if i=0 then a+1 else a,r,i,m,t)
  else if tag = 1 then
    (if t=i+1 then a+(m+2) else a, if t=i+1 then r else r+1,i+1,0,0)
  else if tag=2 then z
  else (a,r,i,m+1,if tag=3 then t+1 else t)

def tag : Sym A → Nat
  | .blank => 0
  | .stop => 1
  | .start => 2
  | .data _ true => 3
  | .data _ false => 4

def step (z : Reg) (x : Sym A) : Reg := act z (tag x)
def finish (z : Reg) :=
  let (a,r,i,_,_) := z
  ((a+r*(i+2))/(i+2))%2

theorem runData (js : List Nat) (f : Nat → (Fin 2 → Option A)) (u a r i m t : Nat) :
    (js.map (fun j => (RowSymbol.data (f j) (decide (j<u)) : Sym A))).foldl step (a,r,i,m,t) =
    (a,r,i,m+js.length,t+(js.map (fun j => decide (j<u))).count true) := by
  induction js generalizing m t with
  | nil => simp
  | cons j l ih =>
    rw [List.map_cons,List.foldl_cons]
    by_cases h : j<u
    · rw [decide_eq_true h]
      rw [show step (a,r,i,m,t) (RowSymbol.data (f j) true) = (a,r,i,m+1,t+1) from rfl,ih]
      simp [h,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
    · rw [decide_eq_false h]
      rw [show step (a,r,i,m,t) (RowSymbol.data (f j) false) = (a,r,i,m+1,t) from rfl,ih]
      simp [h,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

theorem runRow (x : Row (List A)) (hx : fits List.length 2 x) (a r i : Nat) :
    (encodeRow 2 x).foldl step (a,r,i,0,0) =
      (if x.tick=i then a+x.size else a, if x.tick=i then r else r+1,i+1,0,0) := by
  have h := hx.1
  rw [encodeRow,List.foldl_append,List.foldl_append]
  rw [show [RowSymbol.start].foldl (step (A:=A)) (a,r,i,0,0) = (a,r,i,0,0) by rfl]
  rw [runData,unary_width _ _ (by omega)]
  simp [step,act,tag,List.count_replicate, Nat.sub_add_cancel (show 2 ≤ x.size by omega)]

theorem runRows (xs : List (Row (List A))) (hx : ∀ x ∈ xs, fits List.length 2 x)
    (a r i d : Nat) :
    ∃ a' r', (xs.flatMap (encodeRow 2)).foldl step (a,r,i,0,0) =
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
    (List.replicate n RowSymbol.blank).foldl (step (A:=A)) (a,0,0,0,0) = (a+n,0,0,0,0) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,show step (A:=A) (a,0,0,0,0) .blank = (a+1,0,0,0,0) by rfl,ih]
    simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

theorem postBlank (n a r i : Nat) (hi : i ≠ 0) :
    (List.replicate n RowSymbol.blank).foldl (step (A:=A)) (a,r,i,0,0) = (a,r,i,0,0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    rw [show step (A:=A) (a,r,i,0,0) .blank = (a,r,i,0,0) by simp [step,act,tag,hi]]
    exact ih

def zero : Reg := (0,0,0,0,0)
def paintRaw (w : List (Sym A)) := finish (w.foldl step zero)

theorem paint_valid (w : Word (List A)) (hn : w.data ≠ [])
    (h : ∀ x ∈ w.data, fits List.length 2 x) :
    paintRaw (EWord (concrete 2) w) = parity w := by
  change finish ((List.replicate w.pre RowSymbol.blank ++ w.data.flatMap (encodeRow 2) ++
      List.replicate w.post RowSymbol.blank).foldl step (0,0,0,0,0)) = _
  obtain ⟨a,r,hr,he⟩ := runRows w.data h w.pre 0 0 (w.data.length+2)
  rw [List.foldl_append,List.foldl_append,preBlank,Nat.zero_add,hr,Nat.zero_add,postBlank _ _ _ _ (by simpa using hn)]
  simp only [finish,parity,he,Nat.zero_mul,Nat.add_zero]

theorem paint_proper [DecidableEq A] {s : List A} (d : DFA (PadPair A))
    {x y : List (Sym A)} (he : RawEdge 2 s d x y) : paintRaw x ≠ paintRaw y := by
  have aux {x y : List (Sym A)} :
      PullbackEdge (concrete 2) s (sourceRelation d) x y → paintRaw x ≠ paintRaw y := by
    rintro ⟨p,q,hp,ep,eq,rfl,rfl⟩
    rw [paint_valid p (by cases hp; simp) ep,paint_valid q (by cases hp; simp) eq]
    exact bipartite hp
  rcases (rawEdge_iff s d x y).mp he with h|h
  · exact aux h
  · exact (aux h).symm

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
  have hu := Primrec.eq.comp ht (Primrec.succ.comp hi)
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
  have hd := Primrec.nat_add.comp hi (Primrec.const 2)
  exact Primrec.nat_mod.comp (Primrec.nat_div.comp (Primrec.nat_add.comp ha
    (Primrec.nat_mul.comp hr hd)) hd) (Primrec.const 2)

def binaryPaint (v : Table (Sym A)) (x : List Bool) : Nat :=
  finish (PrimFeed.read v binaryAlphabet (binaryCode v) step zero x)

theorem binaryPaint_prim (v : Table (Sym A)) : Primrec (binaryPaint v) := by
  letI : Primcodable (Sym A) := primTable v
  letI : Fintype (Sym A) := finiteTable v
  have ht : Primrec₂ (step (A:=A)) :=
    (act_prim.comp Primrec.fst ((Primrec.dom_fintype tag).comp Primrec.snd)).to₂
  exact finish_prim.comp (PrimFeed.read_prim _ _ _ step zero ht)

def col (v : Table (Sym A)) (x : List Bool) : Fin 2 :=
  ⟨binaryPaint v x,Nat.mod_lt _ (by decide)⟩

theorem paint_proper_binary (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (s : Tape.Config Q G) :
    properColor (colorVertexFixed q g) (colorEdgeFixed q g m s) (col (coloredAlphabetFixed q g)) := by
  intro x y hx hy he hxy
  obtain ⟨x',_,rfl⟩ := (binary_vertex_image ..).mp hx
  obtain ⟨y',_,rfl⟩ := (binary_vertex_image ..).mp hy
  let _ := (TapePatterns.symbolAlphabet q g).eq
  have hpaint := congrArg Fin.val hxy
  simp only [col,binaryPaint,PrimFeed.read_encoded] at hpaint
  apply paint_proper (s:=Tape.encode s) (TapePatterns.stepDFA q g m) (x:=x') (y:=y') _ hpaint
  exact (compiled_same_length_edge ..).mp ((NoPadding.padded_accept ..).mp he)
#print axioms binaryPaint_prim
#print axioms paint_proper_binary
end PrimPaint
