import RevShort
namespace RevTests
open History Machines RawScanners RawDegree RevTape RawGrammar RawAssembly RawPositive LinearDegree
variable {Q G : Type}

def cutStep (p q : A Q G) (z : Bool × p.S × q.S) (a : Symbol Q G) :=
  let (frozen,x,y) := z
  if frozen then z else
    match a with
    | .blank => (false,x,q.step y a)
    | .stop => (p.out (p.step x a),p.init,q.step y a)
    | _ => (false,p.step x a,q.step y a)

def cut (p q : A Q G) : A Q G :=
  ⟨_,prod Machines.boolTable (prod p.tab q.tab),(false,p.init,q.init),cutStep p q,
    fun z => q.out z.2.2⟩

theorem cut_row (p q : A Q G) (x : R Q G) (y : q.S) :
    (row x).foldl (cutStep p q) (false,p.init,y) =
       (p.out ((row x).foldl p.step p.init),p.init,(row x).foldl q.step y) := by
  have hc (cs : List (Column Q G)) (u : p.S) (v : q.S) :
      (cs.map Symbol.data).foldl (cutStep p q) (false,u,v) =
        (false,(cs.map Symbol.data).foldl p.step u,(cs.map Symbol.data).foldl q.step v) := by
    induction cs generalizing u v with
    | nil => rfl
    | cons c cs ih => exact ih (p.step u (.data c)) (q.step v (.data c))
  simp only [RawDegree.row,List.cons_append,List.foldl_cons]
  change ((cols x).map Symbol.data ++ [Symbol.stop]).foldl (cutStep p q)
      (false,p.step p.init (.head x.payload.1),q.step y (.head x.payload.1)) = _
  simp only [List.foldl_append,hc];rfl

/-- Works for any terminal language on the indicated words. In particular,
    distinct terminal rows need not have the same input key. -/
theorem cut_on (p q : A Q G) (pre : Nat) (xs : List (R Q G)) (z : R Q G) (ts : List (R Q G))
    (hp : ∀ r ∈ xs, ¬ acc p (row r)) (hz : acc p (row z)) :
    acc (cut p q) (raw pre (xs++z::ts) 0) ↔ acc q (raw pre (xs++[z]) 0) := by
  have prefixBlank (n : Nat) (v : q.S) :
      (List.replicate n Symbol.blank).foldl (cutStep p q) (false,p.init,v) =
        (false,p.init,(List.replicate n Symbol.blank).foldl q.step v) := by
    induction n generalizing v with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.foldl_cons,List.foldl_cons]; exact ih (q.step v .blank)
  have prefixRows (v : q.S) :
      (xs.flatMap row).foldl (cutStep p q) (false,p.init,v) =
        (false,p.init,(xs.flatMap row).foldl q.step v) := by
    induction xs generalizing v with
    | nil => rfl
    | cons r rs ih =>
      have hf := Bool.eq_false_iff.mpr (hp r List.mem_cons_self)
      simp only [List.flatMap_cons,List.foldl_append,cut_row,hf]
      exact ih (fun _ hh => hp _ (List.mem_cons_of_mem _ hh)) _
  have frozen (w : Text Q G) (v : q.S) :
      w.foldl (cutStep p q) (true,p.init,v) = (true,p.init,v) := by
    induction w with
    | nil => rfl
    | cons r rs ih => exact ih
  unfold acc at hz
  simp only [acc,cut,raw,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
    List.replicate_zero,List.foldl_append,List.foldl_nil,prefixBlank,prefixRows,cut_row,hz,frozen]

theorem separates (a : Table (Symbol Q G)) {i j : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t)
    {x y : Text Q G} (h : arc m s x y) :
    ¬(acc (classifier a i j t) x ↔ acc (classifier a i j t) y) := by
  obtain ⟨u,v,e,rfl,rfl⟩ := h
  rw [classifier_on a hi hj t ht u (liveArc e).1,classifier_on a hi hj t ht v (liveArc e).2]
  have h1 := halt_lt m s t u
  have h2 := halt_lt m s t v
  have h3 := halt_two m s t ht e
  omega

theorem separates_merger (a : Table (Symbol Q G)) {i j f : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (hf : Final s f) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t)
    {x y : Text Q G} (h : mergerRaw m s x y) :
    ¬(acc (cut (finals a f) (classifier a i j t)) x ↔
      acc (cut (finals a f) (classifier a i j t)) y) := by
  obtain ⟨x,y,e,rfl,rfl⟩ := h
  cases e with
  | pack b u z r xs ys ts bs hu hz hr hp j' _ =>
    have e : Arc (original m s) _ _ := Arc.pack b 0 u r _ _ hu hr j'
    obtain ⟨hx,hy⟩ := liveArc e
    have np : ∀ w ∈ u::xs, ¬ acc (finals a f) (row w) := by
      intro w hw
      have hg := hx.2 w (List.mem_cons.mpr ((List.mem_cons.mp hw).imp_right (List.mem_append_left _)))
      exact mt (finals_row a hf w hg).mp (hp w hw)
    have nq : ∀ w ∈ ys, ¬ acc (finals a f) (row w) := by
      intro w hw
      exact mt (finals_row a hf w (hy.2 w (List.mem_append_left _ hw))).mp (prior j' w hw)
    change ¬(acc _ (raw b ((u::xs)++z::r::ts) 0) ↔ acc _ (raw (b+u.size) (ys++r::bs) 0))
    rw [cut_on _ _ _ _ _ _ np ((finals_row a hf _ (liveZ _ _ hz)).mpr hz),
      cut_on _ _ _ _ _ _ nq ((finals_row a hf _ (liveZ _ _ hr)).mpr hr)]
    let x' : Layout Q G := ⟨b,u::(xs++[z]),0⟩
    let y' : Layout Q G := ⟨b+u.size,ys++[r],0⟩
    change ¬(acc _ (encode x') ↔ acc _ (encode y'))
    rw [classifier_on a hi hj t ht x' ⟨hx.1,hx.2⟩,classifier_on a hi hj t ht y' ⟨hy.1,hy.2⟩]
    have h1 := halt_lt m s t x'
    have h2 := halt_lt m s t y'
    have h3 := halt_two m s t ht e
    change haltColor m s t x' ≠ haltColor m s t y' at h3
    omega

theorem twoCover {B : Type} (p : DFA B) (e : List B → List B → Prop)
    (h : ∀ {x y}, e x y → ¬(acc p x ↔ acc p y)) :
    coverPred (universal _) (fun x y => e x y ∨ e y x) [p,negate p] := by
  constructor
  · intro x _
    by_cases hx : acc p x
    · exact ⟨p,by simp,hx⟩
    · exact ⟨negate p,by simp,(negate_ok _ _).mpr hx⟩
  · intro d hd x y _ _ hx hy he
    have hh : acc p x ↔ acc p y := by
      simp at hd
      rcases hd with rfl|rfl
      · exact iff_of_true hx hy
      · exact iff_of_false ((negate_ok _ _).mp hx) ((negate_ok _ _).mp hy)
    exact he.elim (fun e => h e hh) (fun e => h e hh.symm)

theorem positive (a : Table (Symbol Q G)) {i j f : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (hf : Final s f) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t) :
    let p := classifier a i j t
    let q := cut (finals a f) p
    coverPred (universal _) (edge m s) [p,negate p] ∧
    coverPred (universal _) (fun x y => mergerRaw m s x y ∨ mergerRaw m s y x) [q,negate q] :=
  ⟨twoCover _ _ (separates a hi hj t ht),twoCover _ _ (separates_merger a hi hj hf t ht)⟩

theorem restricted_iff (a : Table (Symbol Q G)) {i j f : M Q G} {m : Tape.Machine Q G}
    {s : Tape.Config Q G} (hi : Init s i) (hj : Middle m j) (hf : Final s f) :
    ((∃ ds, coverPred (universal _) (edge m s) ds) ↔ ∃ n, Frames.run (Tape.next m) s n=none) ∧
    ((∃ ds, coverPred (universal _) (fun x y => mergerRaw m s x y ∨ mergerRaw m s y x) ds) ↔
       ∃ n, Frames.run (Tape.next m) s n=none) := by
  have h := (Frames.halting Tape.width s (Tape.next m)).symm.trans
    (Frames.bcl Tape.width s _ (Frames.functional (Tape.next m)))
  constructor
  · constructor
    · rintro ⟨ds,hd⟩
      apply Classical.byContradiction
      intro hn;exact (neither m s (fun n hn' => hn ⟨n,hn'⟩) ds).1 hd
    · intro hh;obtain ⟨t,ht⟩ := h.mp hh
      exact ⟨_,(positive a hi hj hf t ht).1⟩
  · constructor
    · rintro ⟨ds,hd⟩
      apply Classical.byContradiction
      intro hn;exact (neither m s (fun n hn' => hn ⟨n,hn'⟩) ds).2 hd
    · intro hh;obtain ⟨t,ht⟩ := h.mp hh
      exact ⟨_,(positive a hi hj hf t ht).2⟩

#print axioms cut_on
#print axioms positive
#print axioms restricted_iff
end RevTests
