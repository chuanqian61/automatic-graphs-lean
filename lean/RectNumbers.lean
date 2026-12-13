import RectangleExact

namespace RectNumbers
open Machines
variable {A : Type}

/-- A proper coloring by a regular partition with a palette of the indicated length;
    no class accepts outside the domain. An unused color is allowed. -/
def Partition (v : DFA A) (e : List A → List A → Prop) (ds : List (DFA A)) :=
  coverPred v e ds ∧ (∀ d ∈ ds, ∀ x, acc d x → acc v x) ∧
    ds.Pairwise (fun d f => ∀ x, acc d x → ¬acc f x)

def refineCover : DFA A → List (DFA A) → List (DFA A)
  | _, [] => []
  | v, d :: ds => conj v d :: refineCover (conj v (complement d)) ds

theorem refine_correct (v : DFA A) (e : List A → List A → Prop) (ds : List (DFA A))
    (h : coverPred v e ds) :
    (refineCover v ds).length = ds.length ∧ Partition v e (refineCover v ds) := by
  induction ds generalizing v with
  | nil =>
    have hn (x : List A) (hx : acc v x) : False := by
      obtain ⟨_,hm,_⟩ := h.1 x hx
      simp at hm
    exact ⟨rfl,h,by simp [refineCover],by simp [refineCover]⟩
  | cons d ds ih =>
    let r := conj v (complement d)
    have hr (x : List A) : acc r x ↔ acc v x ∧ ¬acc d x := by
      rw [show r = conj v (complement d) by rfl,both,complement_ok]
    have ht : coverPred r e ds := by
      constructor
      · intro x hx
        obtain ⟨hv,hn⟩ := (hr x).mp hx
        obtain ⟨d',hd',ha⟩ := h.1 x hv
        rcases List.mem_cons.mp hd' with rfl|hp
        · exact (hn ha).elim
        · exact ⟨_,hp,ha⟩
      · intro f hf x y hx hy
        exact h.2 _ (List.mem_cons_of_mem _ hf) x y ((hr x).mp hx).1 ((hr y).mp hy).1
    obtain ⟨heq,hc,hs,hp⟩ := ih r ht
    change (conj v d :: refineCover r ds).length = _ ∧ Partition _ _ (conj v d :: refineCover r ds)
    refine ⟨by simp only [List.length_cons,heq],⟨?_,?_⟩,?_,List.pairwise_cons.mpr ⟨?_,hp⟩⟩
    · intro x hx
      by_cases hd : acc d x
      · exact ⟨_,List.mem_cons_self,(both ..).mpr ⟨hx,hd⟩⟩
      · obtain ⟨f,hf,ha⟩ := hc.1 x ((hr x).mpr ⟨hx,hd⟩)
        exact ⟨_,List.mem_cons_of_mem _ hf,ha⟩
    · intro f hf x y hx hy hfx hfy
      rcases List.mem_cons.mp hf with rfl|hf
      · exact h.2 d List.mem_cons_self x y hx hy ((both ..).mp hfx).2 ((both ..).mp hfy).2
      · exact hc.2 _ hf x y (hs f hf x hfx) (hs f hf y hfy) hfx hfy
    · intro f hf x hfx
      rcases List.mem_cons.mp hf with rfl|hf
      · exact ((both ..).mp hfx).1
      · exact ((hr x).mp (hs f hf x hfx)).1
    · intro f hf x hdx hfx
      exact ((hr x).mp (hs f hf x hfx)).2 ((both ..).mp hdx).2

def colorBudget (v : DFA A) (e : List A → List A → Prop) (k : Nat) : Prop :=
  ∃ ds, List.length ds ≤ k ∧ Partition v e ds

def rectBudget (p n : List A → List A → Prop) (k : Nat) : Prop :=
  ∃ rs, List.length rs ≤ k ∧ sepPred p n rs

theorem cover_iff (v : DFA A) (e : List A → List A → Prop) (k : Nat) :
    (∃ ds, List.length ds ≤ k ∧ coverPred v e ds) ↔ colorBudget v e k := by
  constructor
  · rintro ⟨ds,hl,h⟩
    obtain ⟨hl',hp⟩ := refine_correct v e ds h
    exact ⟨_,hl'.symm ▸ hl,hp⟩
  · rintro ⟨ds,hl,h⟩
    exact ⟨ds,hl,h.1⟩

/-- `none` denotes +infinity. -/
def IsMinimum (b : Nat → Prop) : Option Nat → Prop
  | none => ∀ n, ¬ b n
  | some m => b m ∧ ∀ n, b n → m ≤ n

theorem leastWitness (b : Nat → Prop) (n : Nat) (h : b n) : ∃ m, b m ∧ ∀ i, b i → m ≤ i := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hl : ∃ i, i < n ∧ b i
    · obtain ⟨i,hi,hb⟩ := hl
      exact ih i hi hb
    · exact ⟨n,h,fun i hb => Nat.le_of_not_gt (fun hi => hl ⟨i,hi,hb⟩)⟩

theorem minimumExists (b : Nat → Prop) : ∃ m, IsMinimum b m := by
  by_cases h : ∃ n, b n
  · obtain ⟨n,hn⟩ := h
    obtain ⟨i,hi⟩ := leastWitness b n hn
    exact ⟨some i,hi⟩
  · exact ⟨none,fun i hi => h ⟨i,hi⟩⟩

noncomputable def cost (b : Nat → Prop) : Option Nat := Classical.choose (minimumExists b)
theorem spec (b : Nat → Prop) : IsMinimum b (cost b) := Classical.choose_spec (minimumExists b)

theorem congrCost {b c : Nat → Prop} (h : ∀ n, b n ↔ c n) : cost b = cost c :=
  congrArg cost (funext (fun n => propext (h n)))

theorem exact_costs (v : DFA A) (e : List A → List A → Prop) (hne : ∃ u, acc v u)
    (sym : ∀ u w, acc v u → acc v w → e u w → e w u) :
    let D := domainRel v Eq
    let E := domainRel v e
    let χ := colorBudget v e
    let threshold := fun m => χ (binom m (m/2))
    cost (rectBudget D E) = cost χ ∧
    cost (rectBudget Eq E) = cost χ ∧
    cost (rectBudget E D) = cost threshold ∧
    cost (rectBudget E Eq) = cost threshold := by
  exact ⟨congrCost fun m => (diag_budget_pred v e m).trans (cover_iff ..),
    congrCost fun m => (full_diag_budget_pred v e m hne).trans (cover_iff ..),
    congrCost fun m => (edge_diag_restricted_exact_pred v e m sym).trans (cover_iff ..),
    congrCost fun m => (edge_diag_exact_pred v e m sym).trans (cover_iff ..)⟩

#print axioms refine_correct
#print axioms exact_costs
#print axioms spec

/-- Order test for the extended naturals, using an explicit finite witness for a finite cost. -/
def leNat (c : Option Nat) (k : Nat) := ∃ m, c = some m ∧ m ≤ k

theorem leNat_iff (a : Nat → Prop) (mono : ∀ i j, i ≤ j → a i → a j) (k : Nat) :
    leNat (cost a) k ↔ a k := by
  have h := spec a
  constructor
  · rintro ⟨m,hm,hle⟩
    rw [hm] at h
    exact mono m k hle h.1
  · intro hk
    cases he : cost a with
    | none =>
      rw [he] at h
      exact (h k hk).elim
    | some m =>
      rw [he] at h
      exact ⟨m,rfl,h.2 k hk⟩

theorem leColor (v : DFA A) (e : List A → List A → Prop) (k : Nat) :
    leNat (cost (colorBudget v e)) k ↔ colorBudget v e k :=
  leNat_iff _ (fun _ _ h ⟨ds,hl,hp⟩ => ⟨ds,Nat.le_trans hl h,hp⟩) _

theorem leRect (p n : List A → List A → Prop) (k : Nat) :
    leNat (cost (rectBudget p n)) k ↔ rectBudget p n k :=
  leNat_iff _ (fun _ _ h ⟨ds,hl,hp⟩ => ⟨ds,Nat.le_trans hl h,hp⟩) _

theorem exact_thresholds (v : DFA A) (e : List A → List A → Prop)
    (sym : ∀ u w, acc v u → acc v w → e u w → e w u) (m : Nat) :
    let D := domainRel v Eq
    let E := domainRel v e
    let χ := cost (colorBudget v e)
    (leNat (cost (rectBudget E D)) m ↔ leNat χ (binom m (m/2))) ∧
    (leNat (cost (rectBudget E Eq)) m ↔ leNat χ (binom m (m/2))) := by
  exact ⟨(leRect ..).trans (((edge_diag_restricted_exact_pred v e m sym).trans
      (cover_iff ..)).trans (leColor ..).symm),
    (leRect ..).trans (((edge_diag_exact_pred v e m sym).trans (cover_iff ..)).trans
      (leColor ..).symm)⟩

#print axioms exact_thresholds
end RectNumbers
