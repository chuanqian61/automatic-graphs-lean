import PredDFA

/- Greedy recoloring on *arbitrary right-padded word automatic graphs*.
   Input is any finite regular independent cover, not necessarily disjoint.
   The live-mark construction producing the input cover is a separate obligation.
   Degree is measured only inside the stated vertex language. -/
namespace DegreePalette
open Machines VariablePred
variable {A : Type}

def Sym (v : DFA A) (e : DFA (PadPair A)) :=
  ∀ x y, acc v x → acc v y → acc e (zipPad x y) → acc e (zipPad y x)

def Degree (v : DFA A) (e : DFA (PadPair A)) (d : Nat) :=
  ∀ x, acc v x → ∃ l : List (List A), l.length ≤ d ∧
    ∀ y, acc v y → acc e (zipPad x y) → y ∈ l

def Exclusive (v : DFA A) (f : Nat → DFA A) :=
  ∀ x i j, acc v x → acc (f i) x → acc (f j) x → i=j

def Safe (v : DFA A) (e : DFA (PadPair A)) (f : Nat → DFA A) :=
  ∀ i x y, acc v x → acc v y → acc (f i) x → acc (f i) y → ¬acc e (zipPad x y)

def avoid (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (f : Nat → DFA A) (i : Nat) : DFA A :=
  complement (predDFA a v e (conj v (f i)))

theorem avoid_spec (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (f : Nat → DFA A) (i : Nat) (x : List A) (vx : acc v x) :
    acc (avoid a v e f i) x ↔ ¬∃ y, (acc v y ∧ acc (f i) y) ∧ acc e (zipPad x y) := by
  rw [avoid,complement_ok,predDFA_ok]
  simp only [vx,true_and,both,TapePatterns.logicalConv_eq]

def earliest (g : Nat → DFA A) (i : Nat) : DFA A :=
  conj (g i) (complement (disjAll ((List.range i).map g)))

theorem earliest_ok (g : Nat → DFA A) (i : Nat) (x : List A) :
    acc (earliest g i) x ↔ acc (g i) x ∧ ∀ j, j < i → ¬acc (g j) x := by
  rw [earliest,both,complement_ok,disjAll_ok]
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro hn j lt h
    exact hn ⟨g j,List.mem_map.mpr ⟨j,List.mem_range.mpr lt,rfl⟩,h⟩
  · rintro hn ⟨z,hm,hz⟩
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hm
    exact hn j (List.mem_range.mp hj) hz

theorem unique_earliest (g : Nat → DFA A) (x : List A) (i j : Nat)
    (hi : acc (earliest g i) x) (hj : acc (earliest g j) x) : i=j := by
  rw [earliest_ok] at hi hj
  have hn : ¬ i < j := fun h => hj.2 i h hi.1
  have hn' : ¬ j < i := fun h => hi.2 j h hj.1
  omega

theorem min_earliest (g : Nat → DFA A) (x : List A) (i : Nat) (hi : acc (g i) x) :
    ∃ j, j ≤ i ∧ acc (earliest g j) x := by
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ acc (g j) x
    · obtain ⟨j,hj,ha⟩ := h
      obtain ⟨k,hk,he⟩ := ih j hj ha
      exact ⟨k,by omega,he⟩
    · exact ⟨i,Nat.le_refl _,(earliest_ok ..).mpr ⟨hi,fun j hj h' => h ⟨j,hj,h'⟩⟩⟩

theorem space (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (d : Nat)
    (f : Nat → DFA A) (hd : Degree v e d) (hf : Exclusive v f)
    (x : List A) (vx : acc v x) : ∃ i, i ≤ d ∧ acc (earliest (avoid a v e f) i) x := by
  classical
  obtain ⟨l,hl,all⟩ := hd x vx
  by_cases hex : ∃ i, i ≤ d ∧ acc (avoid a v e f i) x
  · obtain ⟨i,hi,ha⟩ := hex
    obtain ⟨j,hj,h⟩ := min_earliest _ _ _ ha
    exact ⟨j,by omega,h⟩
  have bad : ∀ i, ∃ y, i ≤ d → (acc v y ∧ acc (f i) y) ∧ acc e (zipPad x y) := by
    intro i
    by_cases h : i ≤ d
    · have hn : ¬acc (avoid a v e f i) x := fun he => hex ⟨i,h,he⟩
      rw [avoid_spec a v e f i x vx,Classical.not_not] at hn
      obtain ⟨y,hy⟩ := hn
      exact ⟨y,fun _ => hy⟩
    · exact ⟨x,fun he => False.elim (h he)⟩
  let t := fun i => Classical.choose (bad i)
  have ht (i : Nat) (hi : i ≤ d) :
      (acc v (t i) ∧ acc (f i) (t i)) ∧ acc e (zipPad x (t i)) :=
    Classical.choose_spec (bad i) hi
  have nd : ((List.range (d+1)).map t).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    simp only [List.length_range] at hi hj
    intro he
    have xx := (ht i (by omega)).1
    have yy := (ht j (by omega)).1
    rw [he] at xx
    have := hf _ _ _ xx.1 xx.2 yy.2
    omega
  have hp := Checks.pigeonBound (p:=l) nd (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    have h := ht i (Nat.le_of_lt_succ (List.mem_range.mp hi))
    exact all _ h.1.1 h.2)
  simp only [List.length_map,List.length_range] at hp
  omega

def greedy (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :
    List (DFA A) → Nat → DFA A
  | [], _ => emptyDFA A
  | p::ps, i =>
    let f := greedy a v e ps
    disj (conj p (earliest (avoid a v e f) i)) (conj (complement p) (f i))

theorem greedy_ok (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (d : Nat)
    (hd : Degree v e d) (hs : Sym v e) (ps : List (DFA A))
    (hi : ∀ p ∈ ps, ∀ x y, acc v x → acc v y → acc p x → acc p y → ¬acc e (zipPad x y)) :
    Exclusive v (greedy a v e ps) ∧ Safe v e (greedy a v e ps) ∧
    ∀ x, acc v x → (∃ p ∈ ps, acc p x) → ∃ i, i ≤ d ∧ acc (greedy a v e ps i) x := by
  induction ps with
  | nil =>
    have hem (i : Nat) (x : List A) : ¬acc (greedy a v e [] i) x := by
      rw [greedy,emptyDFA,complement_ok]
      exact fun h => h rfl
    exact ⟨fun x i _ _ h => False.elim (hem i x h),
           fun i x _ _ _ h => False.elim (hem i x h),by simp⟩
  | cons p ps ih =>
    obtain ⟨uniq,safe,cov⟩ := ih (fun u hu => hi u (List.mem_cons_of_mem p hu))
    have st (x : List A) (i : Nat) : acc (greedy a v e (p::ps) i) x ↔
        (acc p x ∧ acc (earliest (avoid a v e (greedy a v e ps)) i) x) ∨
        (¬acc p x ∧ acc (greedy a v e ps i) x) := by
      rw [greedy,disj_ok,both,both,complement_ok]
    refine ⟨?_,?_,?_⟩
    · intro x i j vx h1 h2
      rcases (st x i).mp h1 with ⟨hx,h⟩|⟨hx,h⟩ <;>
        rcases (st x j).mp h2 with ⟨hx',h'⟩|⟨hx',h'⟩
      · exact unique_earliest _ _ _ _ h h'
      · exact False.elim (hx' hx)
      · exact False.elim (hx hx')
      · exact uniq x i j vx h h'
    · intro i x y vx vy h1 h2 he
      rcases (st x i).mp h1 with ⟨hx,h⟩|⟨hx,h⟩ <;>
        rcases (st y i).mp h2 with ⟨hy,h'⟩|⟨hy,h'⟩
      · exact hi p List.mem_cons_self x y vx vy hx hy he
      · exact (avoid_spec _ _ _ _ _ x vx).mp ((earliest_ok ..).mp h).1 ⟨y,⟨vy,h'⟩,he⟩
      · exact (avoid_spec _ _ _ _ _ y vy).mp ((earliest_ok ..).mp h').1 ⟨x,⟨vx,h⟩,hs x y vx vy he⟩
      · exact safe i x y vx vy h h' he
    · intro x vx hx
      by_cases h : acc p x
      · obtain ⟨i,hd',he⟩ := space a v e d _ hd uniq x vx
        exact ⟨i,hd',(st x i).mpr (Or.inl ⟨h,he⟩)⟩
      · obtain ⟨i,hd',he⟩ := cov x vx (by
          obtain ⟨u,hu,ha⟩ := hx
          exact ⟨u,(List.mem_cons.mp hu).resolve_left (fun eq => h (eq ▸ ha)),ha⟩)
        exact ⟨i,hd',(st x i).mpr (Or.inr ⟨h,he⟩)⟩

def compact (a : Table A) (v : DFA A) (e : DFA (PadPair A))
    (d : Nat) (ps : List (DFA A)) := (List.range (d+1)).map (greedy a v e ps)

theorem compact_ok (a : Table A) (v : DFA A) (e : DFA (PadPair A)) (d : Nat)
    (hd : Degree v e d) (hs : Sym v e) (ps : List (DFA A))
    (hc : colorCover v e ps) :
    (compact a v e d ps).length = d+1 ∧ coverValid a v e (compact a v e d ps) = true ∧
    Exclusive v (greedy a v e ps) := by
  obtain ⟨uniq,safe,cov⟩ := greedy_ok a v e d hd hs ps hc.2
  refine ⟨by simp [compact],(coverValid_correct ..).mpr ⟨?_,?_⟩,uniq⟩
  · intro x vx
    obtain ⟨i,hi,h⟩ := cov x vx (hc.1 x vx)
    exact ⟨_,List.mem_map.mpr ⟨i,List.mem_range.mpr (by omega),rfl⟩,h⟩
  · intro u hu
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hu
    exact safe i

#print axioms compact_ok
end DegreePalette
