import RevTime
import RevSchur
import RawDegree
namespace RevTape
open History Machines Checks LinearDegree
variable {Q G : Type}

/-- Shift one copy of the *same* full computation. -/
theorem Walk.pair {m : Tape.Machine Q G} (s : Tape.Config Q G)
    {k : Nat} {u z : R Q G} (h : Walk m k u z) :
    ∃ xs ys, Joint (original m s) xs ys ∧ u::xs = ys++[z] ∧ xs.length=k := by
  induction h with
  | nil => exact ⟨[],[],.nil,rfl,rfl⟩
  | cons h _ ih =>
    obtain ⟨xs,ys,j,he,hl⟩ := ih
    exact ⟨_,_,.cons h j,by simp [he],by simp [hl]⟩

theorem no_next (m : Tape.Machine Q G) (s : Tape.Config Q G) (x y : R Q G)
    (h : Z s x) (k : J m x y) : False := by
  have := endTick s _ h
  obtain ⟨n,hx,_,ht,hb,_⟩ := k
  omega

theorem prior {m : Tape.Machine Q G} {s : Tape.Config Q G}
    {xs ys : List (R Q G)} (h : Joint (original m s) xs ys) :
    ∀ r ∈ ys, ¬ Z s r := by
  induction h with
  | nil => simp
  | cons a _ ih =>
    intro r hr he
    rcases List.mem_cons.mp hr with rfl|hr
    · exact no_next m s _ _ he a
    · exact ih _ hr he

/-- The extra length needed for a large input and the power period can be
    satisfied simultaneously. The terminal content may depend arbitrarily on width. -/
theorem monochrome {X : Type} (d : DFA X) (b : X) (k : Nat) (q : Nat → List X) :
    ∃ a n r : Nat, k ≤ n ∧ k ≤ r ∧
      (∀ p, it (fun v => d.step v b) a p =
        it (fun v => d.step v b) (a+(2*n+6)) p) ∧
      (∀ p, (q n).foldl d.step p = (q r).foldl d.step p) ∧
      (∀ p, (q n).foldl d.step p = (q (n+r+3)).foldl d.step p) := by
  let _ := d.tab.eq
  obtain ⟨a,p,hp,hper⟩ := RevSchur.periodic d.tab.values d.tab.all (fun v => d.step v b)
  let L := p*(k+3)
  have hL : k+3 ≤ L := Nat.le_mul_of_pos_left _ hp
  let f (t : Nat) := d.tab.values.map fun v => (q (L*t-3)).foldl d.step v
  obtain ⟨i,j,hi,hj,h₁,h₂⟩ := RevSchur.schur (vectors d.tab.values d.tab.values.length) f
    (fun _ => vec_mem _ (fun _ => d.tab.all _))
  have hLi : L ≤ L*i := Nat.le_mul_of_pos_right _ hi
  have hLj : L ≤ L*j := Nat.le_mul_of_pos_right _ hj
  refine ⟨a,L*i-3,L*j-3,by omega,by omega,?_,?_,?_⟩
  · have hh : 2*(L*i-3)+6=p*((k+3)*i*2) := by
      rw [←Nat.mul_assoc p,←Nat.mul_assoc p]
      change _ = L*i*2
      omega
    rw [hh]
    exact hper _
  · exact fun v => List.map_inj_left.mp h₁ v (d.tab.all _)
  · have hh : L*i-3+(L*j-3)+3 = L*(i+j)-3 := by rw [Nat.mul_add]; omega
    rw [hh]
    exact fun v => List.map_inj_left.mp h₂ v (d.tab.all _)

theorem real_collision (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (h : ∀ n, Frames.run (Tape.next m) s n ≠ none) (d : DFA (RawDegree.Symbol Q G)) :
    ∃ x y, RawDegree.arc m s x y ∧ ∀ p, x.foldl d.step p = y.foldl d.step p := by
  obtain ⟨a,n,_,hn,_,eq,_,_⟩ := monochrome d .blank (Tape.width s) (fun _ => [])
  obtain ⟨hi,hz,w⟩ := traverse m s n (h _) (by omega)
  obtain ⟨xs,ys,j,he,_⟩ := w.pair s
  refine ⟨_,_,⟨_,_,.pack a a _ _ xs ys hi hz j,rfl,rfl⟩,?_⟩
  intro p
  simp only [RawDegree.encode,padWord,he,List.foldl_append,iter,
    show (last s n).size=2*n+6 by rfl,show (first s n).size=2*n+6 by rfl,Nat.add_comm (2*n+6) a]
  rw [←eq,←eq]

inductive Merges (s : Tape.Config Q G) : List (R Q G) → List (R Q G) → Prop
  | nil : Merges s [] []
  | cons {x y z : R Q G} {xs ys} :
      Z s x → Z s y → Z s z → z.size=x.size+y.size →
      Merges s xs ys → Merges s (x::y::xs) (z::ys)

/-- Here the first terminal at the end of the overlap need not coincide
    with the following upper terminal, which is paired to itself. -/
inductive Merger (m : Tape.Machine Q G) (s : Tape.Config Q G) :
    RawDegree.Layout Q G → RawDegree.Layout Q G → Prop
  | pack (a : Nat) (u z t : R Q G) (xs ys ts bs : List (R Q G)) :
      I s u → Z s z → Z s t → (∀ r ∈ u::xs, ¬ Z s r) →
      Joint (original m s) (xs++[z]) ys → Merges s ts bs →
      Merger m s ⟨a,(u::xs)++z::t::ts,0⟩ ⟨a+u.size,ys++t::bs,0⟩

def mergerRaw (m : Tape.Machine Q G) (s : Tape.Config Q G) (x y : RawDegree.Text Q G) :=
  ∃ u v, Merger m s u v ∧ x=RawDegree.encode u ∧ y=RawDegree.encode v

open RawDegree in
theorem replicated (s : Tape.Config Q G) (d : DFA (Symbol Q G))
    {x y z : R Q G} (hx : Z s x) (hy : Z s y) (hz : Z s z)
    (he : z.size=x.size+y.size) (g : d.S → d.S)
    (gx : ∀ p, (row x).foldl d.step p = g p)
    (gy : ∀ p, (row y).foldl d.step p = g p)
    (gz : ∀ p, (row z).foldl d.step p = g p) (k : Nat) :
    ∃ ts bs, Merges s ts bs ∧
      (∀ p, (ts.flatMap row).foldl d.step p = it g (2*k) p) ∧
      (∀ p, (bs.flatMap row).foldl d.step p = it g k p) := by
  induction k with
  | zero => exact ⟨[],[],.nil,fun _ => rfl,fun _ => rfl⟩
  | succ k ih =>
    obtain ⟨ts,bs,h,ht,hb⟩ := ih
    refine ⟨_,_,.cons hx hy hz he h,?_,?_⟩
    · intro p
      simp only [List.flatMap_cons,List.foldl_append,gx,gy,ht]
      exact (it_add g 2 (2*k) p).symm.trans (by rw [show 2+2*k=2*(k+1) by omega])
    · intro p
      simp only [List.flatMap_cons,List.foldl_append,gz,hb]
      exact (it_add g 1 k p).symm.trans (by rw [Nat.add_comm 1 k])

open RawDegree in
theorem forest_collision (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (h : ∀ n, Frames.run (Tape.next m) s n ≠ none) (d : DFA (Symbol Q G)) :
    ∃ x y, mergerRaw m s x y ∧ ∀ p, x.foldl d.step p = y.foldl d.step p := by
  let _ := d.tab.eq
  obtain ⟨a,n,r,hn,hr,eq,h₁,h₂⟩ :=
    monochrome d .blank (Tape.width s) (fun i => row (last s i))
  obtain ⟨hi,hz,w⟩ := traverse m s n (h _) (by omega)
  obtain ⟨xs,ys,j,he,hl⟩ := w.pair s
  let g := fun p => (row (last s n)).foldl d.step p
  obtain ⟨k,hk⟩ := RevSchur.double d.tab.values d.tab.all g
  have hr' : Z s (last s r) := ⟨r,by omega,rfl⟩
  have hq : Z s (last s (n+r+3)) := ⟨_,by omega,rfl⟩
  have hs : (last s (n+r+3)).size = (last s n).size+(last s r).size := by
    simp only [last,frame]; omega
  obtain ⟨ts,bs,bj,ht,hb⟩ := replicated s d hz hr' hq hs g (fun _ => rfl)
    (fun p => (h₁ p).symm) (fun p => (h₂ p).symm) k
  obtain ⟨us,hw⟩ : ∃ us, xs=us++[last s n] := by
    cases ys with
    | nil => simp at he; simp_all
    | cons y ys => exact ⟨ys,(List.cons.inj he).2⟩
  subst xs
  have hp : first s n::us=ys := List.append_cancel_right (show (first s n::us)++[last s n] =
    ys++[last s n] from he)
  subst ys
  have pr := prior j
  refine ⟨_,_,⟨_,_,Merger.pack a _ _ _ _ _ _ _ hi hz hz pr j bj,rfl,rfl⟩,?_⟩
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

#print axioms real_collision
#print axioms forest_collision
end RevTape
