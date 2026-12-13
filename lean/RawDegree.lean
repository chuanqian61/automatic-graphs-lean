import RealDegree
import RawParsing

namespace RawDegree
open LinearDegree RevTape History

variable {Q G : Type}

abbrev Column (Q G : Type) := Option (G ⊕ (Q × G)) × Option (Label Q G) × Bool × Bool
inductive Symbol (Q G : Type) where
  | blank
  | head (p : Phase)
  | data (x : Column Q G)
  | stop
abbrev Text (Q G : Type) := List (Symbol Q G)
abbrev Layout (Q G : Type) := Word (Cell Q G)

def col (x : R Q G) (i : Nat) : Column Q G :=
  ((Tape.encode x.payload.2.state)[i]?, x.payload.2.stack[i]?,
    decide (i < 2*x.payload.2.level+4), decide (i < x.tick))
def cols (x : R Q G) := (List.range (x.size-2)).map (col x)
def row (x : R Q G) : Text Q G := .head x.payload.1 :: (cols x).map Symbol.data ++ [.stop]
def encode (w : Layout Q G) := Machines.padWord Symbol.blank (List.flatMap row) w

def good (x : R Q G) := ∃ n, x.size=2*n+6 ∧ fit n x.payload.2 ∧ x.tick≤2*n+4
def live (w : Layout Q G) := w.data ≠ [] ∧ ∀ x ∈ w.data, good x

def arc (m : Tape.Machine Q G) (s : Tape.Config Q G) (x y : Text Q G) :=
  ∃ u v : Layout Q G, Arc (original m s) u v ∧ x=encode u ∧ y=encode v

def edge (m : Tape.Machine Q G) (s : Tape.Config Q G) (x y : Text Q G) :=
  arc m s x y ∨ arc m s y x

theorem size_row (x : R Q G) (h : good x) : (row x).length = x.size := by
  obtain ⟨n,hs,_⟩ := h
  simp [row,cols,hs]

theorem liveI (s : Tape.Config Q G) (x : R Q G) (h : I s x) : good x := by
  obtain ⟨n,hw,rfl⟩ := h
  exact ⟨n,rfl,⟨Nat.zero_le _,Nat.zero_le _,hw⟩,Nat.zero_le _⟩
theorem liveZ (s : Tape.Config Q G) (x : R Q G) (h : Z s x) : good x := by
  obtain ⟨n,hw,rfl⟩ := h
  exact ⟨n,rfl,⟨Nat.zero_le _,Nat.zero_le _,hw⟩,Nat.le_refl _⟩

theorem liveJoint {m : Tape.Machine Q G} {s : Tape.Config Q G} {xs ys : List (R Q G)}
    (h : Joint (original m s) xs ys) : (∀ x ∈ xs, good x) ∧ (∀ y ∈ ys, good y) := by
  induction h with
  | nil => simp
  | @cons x y xs ys h _ ih =>
    change J m y x at h
    obtain ⟨n,h₁,h₂,ht,hx,hyf,hxf,_⟩ := h
    have hgoodX : good x := ⟨n,h₂.trans h₁,hxf,hx⟩
    have hgoodY : good y := ⟨n,h₁,hyf,by omega⟩
    simpa [hgoodX,hgoodY] using ih

theorem liveArc {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y : Layout Q G}
    (h : Arc (original m s) x y) : live x ∧ live y := by
  cases h with
  | pack a b u z xs ys hu hz j =>
    have hv := liveJoint j
    have hi := liveI s _ hu
    have hq := liveZ s _ hz
    constructor
    · exact ⟨by simp,by simpa [hi] using hv.1⟩
    · refine ⟨by simp,?_⟩
      intro y hy
      rcases List.mem_append.mp hy with h|h
      · exact hv.2 y h
      · simpa [List.mem_singleton.mp h] using hq

def takeData : Text Q G → Option (List (Column Q G) × Text Q G)
  | .stop::w => some ([],w)
  | .data c::w => (takeData w).map (fun (cs,t) => (c::cs,t))
  | _ => none

theorem takeData_ok (l : List (Column Q G)) (w : Text Q G) :
    takeData (l.map Symbol.data ++ .stop::w) = some (l,w) := by
  induction l with
  | nil => rfl
  | cons c l ih => simp [takeData,ih]

theorem extract {A : Type} (xs : List A) (n : Nat) (h : xs.length ≤ n) :
    (List.range n).filterMap (fun i => xs[i]?) = xs := by
  induction n generalizing xs with
  | zero => simp at h; simp [h]
  | succ n ih =>
    cases xs with
    | nil => simp
    | cons a xs =>
      simp only [List.range_succ_eq_map,List.filterMap_cons,List.getElem?_cons_zero,
        List.filterMap_map,Function.comp_def,List.getElem?_cons_succ]
      exact congrArg (a::·) (ih xs (by simpa using h))

theorem unary (i n : Nat) (h : i≤n) :
    ((List.range n).map (fun j => decide (j<i))).count true = i := by
  rw [RawOverlap.unary_width i n h]
  have hz (n : Nat) : (List.replicate n false).count true = 0 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  simp [hz]

def readRow : Text Q G → Option (R Q G × Text Q G)
  | .head p::w => do
    let (cs,t) ← takeData w
    let q ← Tape.decodeAux [] (cs.filterMap Prod.fst)
    let stack := cs.filterMap (fun c => c.2.1)
    let lvl := ((cs.map (fun c => c.2.2.1)).count true - 4)/2
    let tick := (cs.map (fun c => c.2.2.2)).count true
    pure (⟨(p,⟨q,stack,lvl⟩),tick,cs.length+2⟩,t)
  | _ => none

theorem readRow_ok (x : R Q G) (h : good x) (w : Text Q G) :
    readRow (row x ++ w) = some (x,w) := by
  obtain ⟨n,hs,⟨hl,hy,hw⟩,ht⟩ := h
  have sz : x.size-2=2*n+4 := by omega
  have f : 2*x.payload.2.level + 4 ≤ 2*n+4 := by omega
  have tw : (Tape.encode x.payload.2.state).length ≤ 2*n+4 := by rw [Tape.len];exact hw
  have hlev : (2*x.payload.2.level + 4 - 4)/2 = x.payload.2.level := by omega
  simp only [row,List.cons_append,List.append_assoc,List.singleton_append,readRow,
    List.nil_append,takeData_ok,Option.bind_eq_bind,Option.some_bind]
  simp only [Option.bind_eq_bind,Option.some_bind,cols,sz,
    List.filterMap_map,List.map_map,Function.comp_def,col,extract _ _ tw,extract _ _ hy,
    Tape.recover,unary _ _ f,unary _ _ ht,hlev,List.length_map,List.length_range]
  rw [show 2*n+4+2=x.size by omega]
  rfl

end RawDegree

namespace RawDegree
open LinearDegree RevTape History
variable {Q G : Type}

def readBody : Nat → Text Q G → List (R Q G) × Nat
  | 0,w => ([],w.length)
  | n+1,w =>
    match readRow w with
    | none => ([],w.length)
    | some (r,t) => let (rs,p) := readBody n t; (r::rs,p)

theorem body_ok (l : List (R Q G)) (n k : Nat) (hn : l.length ≤ n) (hl : ∀ r ∈ l, good r) :
    readBody n (l.flatMap row ++ List.replicate k Symbol.blank) = (l,k) := by
  induction l generalizing n with
  | nil =>
    cases n with
    | zero => simp [readBody]
    | succ n => cases k <;> simp [readBody,readRow,List.replicate_succ]
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hg := hl x (by simp)
      simp only [List.flatMap_cons,List.append_assoc,readBody,readRow_ok x hg]
      rw [ih n (by simpa using hn) (fun r hr => hl r (by simp [hr]))]

def strip : Text Q G → Nat × Text Q G
  | .blank::xs => let (n,w) := strip xs; (n+1,w)
  | xs => (0,xs)

theorem strip_ok (n k : Nat) (r : R Q G) (l : List (R Q G)) :
    strip (encode ⟨n,r::l,k⟩) = (n,(r::l).flatMap row ++ List.replicate k Symbol.blank) := by
  induction n with
  | zero => simp [encode,Machines.padWord,row,strip]
  | succ n ih =>
    change strip (List.replicate (n+1) Symbol.blank ++ _ ++ _) = _
    rw [List.replicate_succ,List.cons_append,List.cons_append,strip]
    unfold encode Machines.padWord at ih
    rw [ih]

def parse (w : Text Q G) : Layout Q G :=
  let (n,u) := strip w
  let (l,k) := readBody w.length u
  ⟨n,l,k⟩

theorem row_lengths (l : List (R Q G)) (hl : ∀ r ∈ l, good r) :
    (l.flatMap row).length = (l.map Row.size).sum ∧ l.length ≤ (l.flatMap row).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have h := hl x (by simp)
    have sz := size_row x h
    obtain ⟨n,hs,_⟩ := h
    obtain ⟨h₁,h₂⟩ := ih (fun r hr => hl r (by simp [hr]))
    simp only [List.flatMap_cons,List.length_cons,List.length_append,List.map_cons,List.sum_cons]
    constructor <;> omega

theorem word_size (u : Layout Q G) (h : live u) : (encode u).length = spanW u := by
  simp only [encode,Machines.padWord,List.length_append,List.length_replicate,spanW,
    (row_lengths _ h.2).1]

theorem parse_ok (u : Layout Q G) (h : live u) : parse (encode u) = u := by
  have ht := (row_lengths _ h.2).2
  have hl : u.data.length ≤ (encode u).length := by
    simp only [encode,Machines.padWord,List.length_append,List.length_replicate];omega
  obtain ⟨a,l,k⟩ := u
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil h.1
  unfold parse
  rw [strip_ok]
  dsimp only
  rw [body_ok _ _ _ hl h.2]

theorem arc_decoded {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y : Text Q G}
    (h : arc m s x y) :
    Arc (original m s) (parse x) (parse y) ∧ encode (parse x) = x ∧ encode (parse y) = y ∧
    spanW (parse x) = x.length ∧ spanW (parse y) = y.length := by
  obtain ⟨u,v,h,rfl,rfl⟩ := h
  obtain ⟨hu,hv⟩ := liveArc h
  rw [parse_ok u hu,parse_ok v hv]
  exact ⟨h,rfl,rfl,(word_size _ hu).symm,(word_size _ hv).symm⟩

theorem decoded {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y : Text Q G}
    (h : edge m s x y) :
    adj (original m s) (parse x) (parse y) ∧ encode (parse y) = y ∧ spanW (parse x) = x.length := by
  rcases h with h|h
  · obtain ⟨a,_,e,sz,_⟩ := arc_decoded h
    exact ⟨Or.inl a,e,sz⟩
  · obtain ⟨a,e,_,_,sz⟩ := arc_decoded h
    exact ⟨Or.inr a,e,sz⟩

def tint (x : Text Q G) : Fin 2 := ⟨color (parse x),Nat.mod_lt _ (by decide)⟩

theorem edge_two {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y : Text Q G}
    (h : edge m s x y) : tint x ≠ tint y :=
  fun he => (properTwo (decoded h).1).2.2 (congrArg Fin.val he)

theorem raw_bound (m : Tape.Machine Q G) (s : Tape.Config Q G) (x : Text Q G)
    (ys : List (Text Q G)) (nd : ys.Nodup) (h : ∀ y ∈ ys, edge m s x y) :
    ys.length ≤ peak x.length := by
  have hh := degree (original m s) x ys nd parse (fun y hy => (decoded (h _ hy)).1) (by
    intro y hy z hz e
    exact (decoded (h y hy)).2.1.symm.trans ((congrArg encode e).trans (decoded (h z hz)).2.1))
  cases ys with
  | nil => exact Nat.zero_le _
  | cons y ys => rwa [(decoded (h y (by simp))).2.2] at hh

theorem raw_exact (m : Tape.Machine Q G) (s : Tape.Config Q G) (hs : Tape.width s ≤ 4)
    (N : Nat) : ∃ x : Text Q G, ∃ ys : List (Text Q G),
      x.length=N ∧ ys.Nodup ∧ ys.length=peak N ∧ ∀ y ∈ ys, edge m s x y := by
  by_cases h : 6 ≤ N
  · obtain ⟨x,ys,hx,nd,le,e⟩ := maxAttained m s hs N h
    by_cases hp : peak N = 0
    · exact ⟨List.replicate N .blank,[],by simp [hp]⟩
    have hv (y : Layout Q G) (hy : y ∈ ys) : live x ∧ live y := by
      rcases e y hy with he | he
      · exact liveArc he
      · exact (liveArc he).symm
    have hy : ∃ y, y ∈ ys := List.exists_mem_of_ne_nil ys (fun hn => hp (by simp [← le,hn]))
    obtain ⟨y,hy⟩ := hy
    refine ⟨encode x,ys.map encode,(word_size x (hv y hy).1).trans hx,?_,by simp [le],?_⟩
    · apply OutputGrowth.map_unique encode nd
      intro a ha b hb eq
      exact (parse_ok _ (hv _ ha).2).symm.trans ((congrArg parse eq).trans (parse_ok _ (hv _ hb).2))
    · intro z hz
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
      rcases e w hw with he|he
      · exact Or.inl ⟨x,w,he,rfl,rfl⟩
      · exact Or.inr ⟨w,x,he,rfl,rfl⟩
  · have hp : peak N=0 := by unfold peak;omega
    exact ⟨List.replicate N .blank,[],by simp [hp]⟩

#print axioms raw_bound
#print axioms raw_exact
#print axioms edge_two
end RawDegree
