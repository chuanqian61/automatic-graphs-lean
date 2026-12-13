import WidePositive
import WideEnd
namespace FixedSource
open A07Standard RevTape RawDegree LinearDegree Machines RevTests Checks
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)

theorem wide_replicated (d : DFA (Sym Q)) {x y z : Row Q}
    (hx : anyZ S x) (hy : anyZ S y) (hz : anyZ S z)
    (he : z.size=x.size+y.size) (hp : z.payload=x.payload) (g : d.S → d.S)
    (gx : ∀ p, (row x).foldl d.step p = g p)
    (gy : ∀ p, (row y).foldl d.step p = g p)
    (gz : ∀ p, (row z).foldl d.step p = g p) (k : Nat) :
    ∃ ts bs, Batch S ts bs ∧
      (∀ p, (ts.flatMap row).foldl d.step p = it g (2*k) p) ∧
      (∀ p, (bs.flatMap row).foldl d.step p = it g k p) := by
  induction k with
  | zero => exact ⟨[],[],.nil,fun _ => rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨ts,bs,h,ht,hb⟩ := ih
    refine ⟨_,_,.cons hx hy hz hp he h,?_,?_⟩
    · intro p
      simp only [List.flatMap_cons,List.foldl_append,gx,gy,ht]
      exact (it_add g 2 (2*k) p).symm.trans (by rw [show 2+2*k=2*(k+1) by omega])
    · intro p
      simp only [List.flatMap_cons,List.foldl_append,gz,hb]
      exact (it_add g 1 k p).symm.trans (by rw [Nat.add_comm 1 k])

theorem wide_collision (b : ℕ)
    (h : ∀ n, Frames.run (Tape.next (tape S)) (seed S b) n ≠ none) (d : DFA (Sym Q)) :
    ∃ x y, WideRaw S b x y ∧ ∀ p, x.foldl d.step p = y.foldl d.step p := by
  let s := seed S b
  let _ := d.tab.eq
  obtain ⟨a,n,r,hn,hr,eq,h₁,h₂⟩ :=
    monochrome d .blank (b+4) (fun i => row (last s i))
  obtain ⟨_,_,w⟩ := traverse (tape S) s n (h _) (by dsimp [s];rw [width];omega)
  obtain ⟨xs,ys,j,he,hl⟩ := w.pair (seed S 0)
  let g := fun p => (row (last s n)).foldl d.step p
  obtain ⟨k,hk⟩ := RevSchur.double d.tab.values d.tab.all g
  have terminalAtWidth (l : ℕ) (hl : b < 2*l) : anyZ S (last s l) :=
    ⟨b,2*l-b-1,(wide_evenZ S b _ l (by omega)).symm⟩
  have hi : trueI S b (first s n) := ⟨2*n-b-1,(wide_evenI S b _ n (by omega)).symm⟩
  have hz := terminalAtWidth n (by omega)
  have hr' := terminalAtWidth r (by omega)
  have hq := terminalAtWidth (n+r+3) (by omega)
  have hs : (last s (n+r+3)).size = (last s n).size+(last s r).size := by
    simp only [last,frame]; omega
  obtain ⟨ts,bs,bj,ht,hb⟩ := wide_replicated S d hz hr' hq hs rfl g (fun _ => rfl)
    (fun p => (h₁ p).symm) (fun p => (h₂ p).symm) k
  obtain ⟨us,hw⟩ : ∃ us, xs=us++[last s n] := by
    cases ys with
    | nil => simp at he; simp_all
    | cons y ys => exact ⟨ys,(List.cons.inj he).2⟩
  subst xs
  have hp : first s n::us=ys := List.append_cancel_right (show (first s n::us)++[last s n] =
    ys++[last s n] from he)
  subst ys
  have pr := preZ (S:=S) j
  refine ⟨_,_,⟨_,_,WideMerge.pack a _ _ _ _ _ _ _ hi hz hz pr j bj,rfl,rfl⟩,?_⟩
  intro p
  have tail (u) : ((last s n::ts).flatMap row).foldl d.step u =
      (bs.flatMap row).foldl d.step u := by
    simp only [List.flatMap_cons,List.foldl_append,ht,hb]
    exact (it_add g 1 (2*k) u).symm.trans (by rw [Nat.add_comm 1]; exact hk u)
  have hf : ((first s n::us)++last s n::last s n::ts) =
      ((first s n::us)++[last s n])++(last s n::ts) := by simp
  change (Machines.padWord _ _ _).foldl _ _ = (Machines.padWord _ _ _).foldl _ _
  simp only [padWord,hf,List.replicate_zero,List.append_nil,
    show (first s n).size=2*n+6 by rfl]
  rw [show (first s n::us)++last s n::bs = ((first s n::us)++[last s n])++bs by simp]
  rw [List.flatMap_append,List.flatMap_append]
  simp only [List.foldl_append,iter]
  rw [←eq,tail]
  simp only [List.flatMap_append,List.foldl_append]

theorem wide_negative (b : ℕ)
    (h : ¬ ∃ n, Frames.run (Tape.next (tape S)) (seed S b) n = none) (ds : List (DFA (Sym Q))) :
    ¬ PortsRC.cover (universal _) (WideRaw S b) ds :=
  noCover _ (wide_collision S b (fun n hn => h ⟨n,hn⟩)) ds

theorem wide_iff (a : Table (Sym Q)) (q : Table (FoldedTape.State Q))
    (g : Table (FoldedTape.Cell TapeAlphabet)) (b : ℕ) :
    (∃ cs, PortsRC.cover (universal _) (WideRaw S b) cs) ↔
    ∃ n, Frames.run (Tape.next (tape S)) (seed S b) n=none := by
  constructor
  · rintro ⟨cs,h⟩
    exact Classical.byContradiction (fun hh => wide_negative S b hh cs h)
  · intro h
    obtain ⟨d,hd⟩ := wide_positive S a q g b _ (endTest_weak S a) h
    exact ⟨_,hd⟩

#print axioms wide_collision
#print axioms wide_iff
end FixedSource
