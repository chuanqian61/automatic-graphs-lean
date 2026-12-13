import GapDecide

namespace Gap
open Machines
variable {A : Type}

theorem union_bound {X : Type} (l : List X) (f g h : X → Bool)
    (H : ∀ i, f i = true → g i = true ∨ h i = true) :
    l.countP f ≤ l.countP g + l.countP h := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.countP_cons]
    by_cases hf : f i = true
    · rcases H _ hf with hg|hh <;> simp only [*,if_true] <;> omega
    · rw [if_neg hf]; omega

theorem single {X : Type} [DecidableEq X] (l : List X) (j : X) (nd : l.Nodup) :
    l.countP (fun i => decide (i=j)) ≤ 1 := by
  rw [List.countP_eq_length_filter]
  exact Checks.pigeonBound (p:=[j]) (nd.sublist List.filter_sublist)
    (fun i hi => by simpa using (List.mem_filter.mp hi).2)

theorem distinct_range (N : Nat) : (List.finRange N).Nodup := by
  rw [List.Nodup,List.pairwise_iff_getElem]
  intro i j hi hj hij
  simp [List.getElem_finRange,Fin.ext_iff,Nat.ne_of_lt hij]

namespace Mark
variable (m : Mark A) (a : Table A)
abbrev Idx := Fin (m.q * m.cap + 1)
abbrev Bank := m.Idx → Option (m.S × A)
abbrev Pool := m.S × m.Bank
def empty : m.Pool := (m.d.init,fun _ => none)
def live (q : m.S) := nonemptyFast a {m.d with init := q}
theorem live_ok (q : m.S) :
    m.live a q = true ↔ ∃ z, m.suffix z q = true :=
  nonemptyFast_correct _ _

def occupied (b : m.Bank) (i : m.Idx) := (b i).elim false (fun z => m.live a z.1)
def hits (b : m.Bank) (z : List A) (i : m.Idx) := (b i).elim false (fun t => m.suffix z t.1)
def labels := List.finRange (m.q*m.cap+1)
def alloc (b : m.Bank) : m.Idx :=
  (m.labels.find? (fun i => !m.occupied a b i)).getD 0

theorem capacity (b : m.Bank)
    (hb : ∀ z, m.labels.countP (m.hits b z) ≤ m.cap) :
    m.labels.countP (m.occupied a b) ≤ m.q*m.cap := by
  letI := m.d.tab.eq
  let cover := fun (S : List m.S) i =>
    (b i).elim false (fun t => m.live a t.1 && decide (t.1 ∈ S))
  have lim : ∀ S, m.labels.countP (cover S) ≤ S.length*m.cap := by
    intro S
    induction S with
    | nil =>
      have z : m.labels.countP (cover []) = 0 := by
        apply List.countP_eq_zero.mpr
        intro i _
        simp only [cover]
        cases b i <;> simp
      rw [z]; omega
    | cons p l ih =>
      have hw : ∃ z, m.live a p = true → m.suffix z p = true := by
        by_cases ht : m.live a p = true
        · obtain ⟨z,hz⟩ := (m.live_ok a p).mp ht
          exact ⟨z,fun _ => hz⟩
        · exact ⟨[],fun h => False.elim (ht h)⟩
      obtain ⟨z,hz⟩ := hw
      have h : ∀ i, cover (p::l) i = true → cover l i = true ∨ m.hits b z i = true := by
        intro i
        simp only [cover,hits]
        cases b i with
        | none => simp
        | some t =>
          simp only [Option.elim_some,Bool.and_eq_true,decide_eq_true_eq,List.mem_cons]
          rintro ⟨h,h'|h'⟩
          · right; rw [h']; exact hz (h' ▸ h)
          · exact Or.inl ⟨h,h'⟩
      rw [List.length_cons,Nat.succ_mul]
      exact Nat.le_trans (union_bound _ _ _ _ h) (Nat.add_le_add ih (hb z))
  have eq : m.occupied a b = cover m.d.tab.values := by
    funext i
    simp only [occupied,cover]
    cases b i <;> simp [m.d.tab.all]
  rw [eq]
  exact lim _

theorem free (b : m.Bank) (hb : ∀ z, m.labels.countP (m.hits b z) ≤ m.cap) :
    m.occupied a b (m.alloc a b) = false := by
  unfold alloc
  cases h : m.labels.find? (fun i => !m.occupied a b i) with
  | some i => have hh := List.find?_some h; simpa using hh
  | none =>
    have he : m.labels.countP (m.occupied a b) = m.labels.length := by
      apply List.countP_eq_length.mpr
      intro i hi
      have hh := List.find?_eq_none.mp h i hi
      simpa using hh
    have hc := m.capacity a b hb
    rw [he,labels,List.length_finRange] at hc
    omega
end Mark
end Gap
