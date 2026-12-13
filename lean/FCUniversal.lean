import FCFilter
import FCBinary
namespace FCUniversal
open FCKey Machines TapePatterns RawAssembly RawScanners FCRawSwitch FCSlotDFA FCWordDFA FCSegments PrimDFA
variable {A Q G B : Type}
def composite (d : DFA (Option B)) (f : B → Option ℕ) :=
  merge (static (List ℕ) d) (FCGuard.guard f) (· && ·)

theorem composed (d : DFA (Option B)) (f : B → Option ℕ) (p : List ℕ)
    [DecidableEq d.S] (x : List (Option B)) :
    acc (castFamily (composite d f) p) x ↔
    acc d x ∧ acc (castFamily (FCGuard.guard f) p) x := by
  have hs := mergeSim (static (List ℕ) d) (FCGuard.guard f) (fun _ => d)
    (castFamily (FCGuard.guard f)) p (· && ·) (static_sim d p) (FCBinary.selfSim _ p)
  exact (sim_correct _ _ p hs x).trans (both d _ x)

theorem compositePR (a : Table B) (d : DFA (Option B)) (f : B → Option ℕ)
    (ed : DFA (Option B × Option B)) :
    Primrec (FCBinary.number (optionTable a) (composite d f) ed) := by
  letI : Primcodable B := primTable a
  letI : Fintype (Option B) := finiteTable (optionTable a)
  letI : Primcodable d.S := primTable d.tab
  letI : Fintype d.S := finiteTable d.tab
  letI : Fintype (d.S × Option B) := finiteTable (Machines.prod d.tab (optionTable a))
  exact FCBinary.number_prim (optionTable a) (merge (static (List ℕ) d) (FCGuard.guard f) (· && ·)) ed

theorem unique {x y : List (List B)} (h : encode x = encode y) : x = y := by
  have h₁ := (split_exact (encode x) x).mpr rfl
  have h₂ := (split_exact (encode x) y).mpr h
  exact congrArg Prod.fst (h₁.symm.trans h₂)

variable (D : Setup A Q G)
def column (z : Col A Q G) : Option ℕ := (extract z.1.2.1).map (alphabetIndex D.a)
def family := composite (dom (atlas D) eligible) (column D)
def relation : DFA (Letter A Q G × Letter A Q G) := conj (allBy aligned)
  (preMap (build (passDFA (atlas D) eligible) (changed (atlas D)) true) pack)
def param := D.s.map (alphabetIndex D.a)

theorem map_column (x : Slot (Symbol A Q G)) : x.filterMap (column D) = param D ↔ reads x = D.s := by
  have h : x.filterMap (column D) = (reads x).map (alphabetIndex D.a) := by
    induction x with
    | nil => rfl
    | cons a x ih =>
      simp only [List.filterMap_cons,column,reads,readKey,payload,FCSlotDFA.base,List.map_cons] at *
      cases ha : extract a.1.2.1 <;> simp [ha,ih]
  rw [h]
  exact ⟨PrimLiteral.mapAlpha_inj D.a,congrArg (List.map (alphabetIndex D.a))⟩

theorem dom_ok (T : Source B) (e : B → Bool) (x : Raw B) :
    acc (dom T e) x ↔ IsVertex T e x :=
  (serialize_recognizes (letters T) (dom T e) x).symm.trans (vertex_exact T e x)

theorem rel_ok (x y : Raw (Symbol A Q G)) :
    FixedBlocks.sameLengthEdge (relation D) x y ↔ IsEdge (atlas D) eligible x y :=
  (NoPadding.padded_accept (relation D) x y).symm.trans
    ((serialize_recognizes (columns (atlas D)) (edge (atlas D) eligible) (zipPad x y)).symm.trans
      (edge_exact (atlas D) eligible x y))

theorem vertex [DecidableEq (dom (atlas D) eligible).S] (x : Raw (Symbol A Q G)) :
    acc (castFamily (family D) (param D)) x ↔ IsVertex (fixed D) eligible x := by
  rw [family,composed,dom_ok]
  constructor
  · rintro ⟨⟨xs,rfl,hne,hs⟩,hg⟩
    rw [FCGuard.exactGuard] at hg
    exact ⟨xs,rfl,hne,fun s h => (good D s).mpr ⟨hs s h,(map_column D s).mp (hg s h)⟩⟩
  · rintro ⟨xs,rfl,hne,hs⟩
    refine ⟨⟨xs,rfl,hne,fun s h => ((good D s).mp (hs s h)).1⟩,?_⟩
    rw [FCGuard.exactGuard]
    exact fun s h => (map_column D s).mpr ((good D s).mp (hs s h)).2

theorem guard_on (x : Raw (Symbol A Q G)) (hx : IsVertex (fixed D) eligible x)
    (ws : List (Slot (Symbol A Q G))) (h : x = encode ws) :
    ∀ s ∈ ws, reads s = D.s := by
  obtain ⟨xs,rfl,_,hs⟩ := hx
  obtain rfl := unique h
  exact fun s hs' => ((good D s).mp (hs s hs')).2

theorem pair (x y : Raw (Symbol A Q G)) (hx : IsVertex (fixed D) eligible x)
    (hy : IsVertex (fixed D) eligible y) :
    FixedBlocks.sameLengthEdge (relation D) x y ↔ IsEdge (fixed D) eligible x y := by
  rw [rel_ok]
  apply exists_congr
  intro ws
  apply and_congr_right; intro ha
  apply and_congr_right; intro hb
  apply and_congr_right; intro _
  refine and_congr ?_ Iff.rfl
  apply forall_congr'
  intro w
  apply forall_congr'
  intro hw
  exact (pass D w (guard_on D x hx _ ha _ (List.mem_map_of_mem hw))
    (guard_on D y hy _ hb _ (List.mem_map_of_mem hw))).symm

noncomputable def number := FCBinary.number (letters (atlas D)) (family D) (relation D)

theorem primitive : Primrec (number D) :=
  compositePR (Machines.prod (FCRawSwitch.alphabet (atlas D)) Machines.boolTable)
    (dom (atlas D) eligible) (column D) (relation D)
end FCUniversal
#print axioms FCUniversal.primitive
#print axioms FCUniversal.pair
#print axioms FCUniversal.vertex
