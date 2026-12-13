import ForestWalk
namespace ForestWalk
open Machines

variable {X A : Type}

def Path (r : X → X → Prop) (p : Nat → X) (k : Nat) :=
  ∀ i, i < k → r (p i) (p (i+1))

def NoTurn (p : Nat → X) (k : Nat) :=
  ∀ i, i < k-1 → p i ≠ p (i+2)

structure TreeLike (r : X → X → Prop) : Prop where
  sym : ∀ x y, r x y → r y x
  loopless : ∀ x, ¬r x x
  noCycle : ∀ (p : Nat → X) n, 3 ≤ n → Path r p n → p 0 = p n →
    (∀ i j, i < j → j < n → p i ≠ p j) → False

theorem no_repeat {r : X → X → Prop} (fr : TreeLike r)
    {p : Nat → X} {k : Nat} (hp : Path r p k) (ht : NoTurn p k)
    (a b : Nat) (h : a < b) (hb : b ≤ k) : p a ≠ p b := by
  suffices st : ∀ n i, 0 < n → i+n ≤ k → p i ≠ p (i+n) by
    have e := st (b-a) a (by omega) (by omega)
    rwa [show a+(b-a) = b by omega] at e
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro i hn hin eq
    by_cases h1 : n=1
    · subst n
      have e := hp i (by omega)
      rw [←eq] at e
      exact fr.loopless _ e
    by_cases h2 : n=2
    · subst n
      exact ht i (by omega) eq
    apply fr.noCycle (fun j => p (i+j)) n (by omega) _ eq
    · intro u v lt hv
      have he := ih (v-u) (by omega) (i+u) (by omega) (by omega)
      rwa [show i+u+(v-u)=i+v by omega] at he
    · intro j hj
      exact hp (i+j) (by omega)

theorem geodesic {r : X → X → Prop} (fr : TreeLike r)
    {p u : Nat → X} {k m : Nat} (hp : Path r p k) (ht : NoTurn p k)
    (hu : Path r u m) (h0 : p 0 = u 0) (hl : p k = u m) : k ≤ m := by
  induction m generalizing p k with
  | zero =>
    by_cases h : k=0
    · omega
    exact False.elim (no_repeat fr hp ht 0 k (by omega) (by omega) (h0.trans hl.symm))
  | succ m ih =>
    have hu' : Path r u m := fun i hi => hu i (by omega)
    by_cases hz : k=0
    · omega
    by_cases hh : p (k-1) = u m
    · have hb := ih (k:=k-1) (p:=p) (fun i hi => hp i (by omega))
        (fun i hi => ht i (by omega)) hu' h0 hh
      omega
    let p' : Nat → X := fun i => if i ≤ k then p i else u m
    have old (i : Nat) (hi : i ≤ k) : p' i = p i := if_pos hi
    have end' : p' (k+1) = u m := if_neg (by omega)
    have hp' : Path r p' (k+1) := by
      intro i hi
      by_cases h : i=k
      · subst i
        rw [old k (by omega),end',hl]
        exact fr.sym _ _ (hu m (by omega))
      rw [old i (by omega),old (i+1) (by omega)]
      exact hp i (by omega)
    have ht' : NoTurn p' (k+1) := by
      intro i hi
      by_cases h : i+2 ≤ k
      · rw [old i (by omega),old (i+2) h]
        exact ht i (by omega)
      rw [old i (by omega),show i+2=k+1 by omega,end',show i=k-1 by omega]
      exact hh
    have hb := ih hp' ht' hu' ((old 0 (by omega)).trans h0) end'
    omega

def rel (e : DFA (Option A × Option A)) (x y : List A) := acc e (zipPad x y)

def AtDistance (e : DFA (Option A × Option A)) (k n : Nat) :=
  ∃ p : Nat → List A, (∀ i, i ≤ k → (p i).length = n) ∧ Path (rel e) p k ∧
    ∀ (u : Nat → List A) m, Path (rel e) u m → p 0 = u 0 → p k = u m → k ≤ m

theorem walk_distance (e : DFA (Option A × Option A)) (fr : TreeLike (rel e)) (k n : Nat)
    (w : Walk e k n) : AtDistance e k n := by
  obtain ⟨p,len,edges,nb⟩ := w
  exact ⟨p,len,edges,fun u m hu h0 hl => geodesic fr edges nb hu h0 hl⟩

theorem diameter_bound (a : Table A) (e : DFA (Option A × Option A)) (fr : TreeLike (rel e))
    (k n : Nat) (hk : 1 ≤ k) (w : Walk e k n) :
    ∃ m, 1 ≤ m ∧ m < e.tab.values.length ^ k * 2^(k-1) ∧ AtDistance e k m := by
  obtain ⟨m,hm,hm',hw⟩ := short_walk a e k n hk (fr.loopless []) w
  exact ⟨m,hm,hm',walk_distance e fr _ _ hw⟩

theorem subsequence (a : Table A) (e : DFA (Option A × Option A)) (fr : TreeLike (rel e))
    (h : ∀ k, 1 ≤ k → ∃ n, Walk e k n) (N : Nat) :
    ∃ k m, 1 ≤ k ∧ N < m ∧ m < e.tab.values.length ^ k * 2^(k-1) ∧ AtDistance e k m := by
  let k := (words a N).length+1
  have hk : 1 ≤ k := Nat.le_add_left _ _
  obtain ⟨n,hn⟩ := h k hk
  obtain ⟨m,_,hm,w⟩ := short_walk a e k n hk (fr.loopless []) hn
  refine ⟨k,m,hk,?_,hm,walk_distance e fr _ _ w⟩
  obtain ⟨p,len,edges,nb⟩ := w
  let _ := a.eq
  by_cases lt : N < m
  · exact lt
  have nd : ((List.range (k+1)).map p).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map,List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_range]
    simp only [List.length_range] at hj
    exact no_repeat fr (p:=p) (k:=k) edges nb i j hij (by omega)
  have wrong := Checks.pigeonBound (p:=words a N) nd (by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
    apply words_complete
    rw [len i (Nat.le_of_lt_succ (List.mem_range.mp hi))]
    omega)
  simp only [List.length_map,List.length_range] at wrong
  dsimp [k] at wrong
  omega

theorem distance_walk (e : DFA (Option A × Option A)) (k n : Nat)
    (w : AtDistance e k n) : Walk e k n := by
  obtain ⟨p,len,edges,geod⟩ := w
  refine ⟨p,len,edges,?_⟩
  intro i hi he
  let u := fun j => if j < i then p j else p (j+2)
  have lo (j : Nat) (hj : j ≤ i) : u j = p j := by
    by_cases h : j=i
    · subst j; simpa [u] using he.symm
    exact if_pos (by omega)
  have high (j : Nat) (hj : i ≤ j) : u j = p (j+2) := if_neg (by omega)
  have hu : Path (rel e) u (k-2) := by
    intro j hj
    by_cases h : j < i
    · rw [lo j (by omega),lo (j+1) (by omega)]
      exact edges j (by omega)
    rw [high j (by omega),high (j+1) (by omega)]
    exact edges (j+2) (by omega)
  have bad := geod u (k-2) hu (lo 0 (by omega)).symm (by
    rw [high (k-2) (by omega),show k-2+2=k by omega])
  omega

theorem forest_test (a : Table A) (e : DFA (Option A × Option A)) (fr : TreeLike (rel e))
    (k : Nat) : existsWalk a e k = true ↔ ∃ n, AtDistance e k n := by
  rw [existsWalk_spec]
  exact ⟨fun ⟨n,h⟩ => ⟨n,walk_distance _ fr k n h⟩,
         fun ⟨n,h⟩ => ⟨n,distance_walk _ k n h⟩⟩

theorem forest_gap (a : Table A) (e : DFA (Option A × Option A)) (fr : TreeLike (rel e))
    (h : ∀ k, 1 ≤ k → ∃ n, AtDistance e k n) (N : Nat) :
    ∃ k m, 1 ≤ k ∧ N < m ∧ m < e.tab.values.length ^ k * 2^(k-1) ∧ AtDistance e k m := by
  apply subsequence a e fr _ N
  intro k hk
  obtain ⟨n,hn⟩ := h k hk
  exact ⟨n,distance_walk _ k n hn⟩

#print axioms forest_gap
#print axioms forest_test
#print axioms diameter_bound
#print axioms subsequence
end ForestWalk
