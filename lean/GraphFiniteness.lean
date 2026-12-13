import OrdinaryColor
import RectangleExact

namespace Machines
variable {A : Type}

def boundedCliques (v : DFA A) (e : DFA (PadPair A)) : Prop :=
  ∃ b, ∀ n, (∃ ws : Fin n → List A, tupleClique v e ws) → n ≤ b

def finiteColor (v : DFA A) (e : DFA (PadPair A)) : Prop :=
  ∃ k, ∃ f : List A → Fin (k+1), properColor v e f

def regularColor (v : DFA A) (e : DFA (PadPair A)) : Prop :=
  ∃ ds : List (DFA A), colorCover v e ds

theorem clique_restrict (v : DFA A) (e : DFA (PadPair A)) {n m : Nat}
    (hn : n ≤ m) (ws : Fin m → List A) (h : tupleClique v e ws) :
    tupleClique v e (fun i : Fin n => ws (Fin.castLE hn i)) :=
  ⟨fun i => h.1 (Fin.castLE hn i),fun i j hij => h.2 (Fin.castLE hn i) (Fin.castLE hn j) hij⟩

theorem bcl_sigma_one (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :
    boundedCliques v e ↔ ∃ n, bclWitness a v e n = true := by
  rw [bclWitness_correct]
  constructor
  · rintro ⟨b,hb⟩
    exact ⟨b,fun h => Nat.not_succ_le_self _ (hb _ h)⟩
  · rintro ⟨b,hb⟩
    refine ⟨b,?_⟩
    rintro n ⟨ws,hws⟩
    by_cases hn : n ≤ b
    · exact hn
    · exact False.elim (hb ⟨_,clique_restrict v e (by omega) ws hws⟩)

theorem bcl_complement_pi_one (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :
    ¬boundedCliques v e ↔ ∀ n, hasClique a v e (n+1) = true := by
  rw [bcl_sigma_one a v e,not_exists]
  simp [bclWitness]

theorem finite_mono_bound (v : DFA A) (e : DFA (PadPair A)) :
    finiteColor v e → boundedCliques v e := by
  rintro ⟨k,f,hf⟩
  refine ⟨k+1,?_⟩
  rintro n ⟨ws,hws⟩
  let l := List.finRange n
  let col := fun i : Fin n => f (ws i)
  have hn : (l.map col).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hi' : i < n := by simpa [l] using hi
    have hj' : j < n := by simpa [l] using hj
    have h : col ⟨i,hi'⟩ ≠ col ⟨j,hj'⟩ :=
      hf _ _ (hws.1 _) (hws.1 _) (hws.2 ⟨i,hi'⟩ ⟨j,hj'⟩ hij).2
    simpa [l,List.getElem_finRange] using h
  have h := Checks.pigeonBound (p:=List.finRange (k+1)) hn
    (fun i _ => finRange_mem i)
  simpa [l] using h

private theorem position_cover (ds : List (DFA A)) (w : List A)
    (h : ∃ d ∈ ds, acc d w) :
    ∃ (i : Fin (ds.length+1)), ∃ hi : i.val < ds.length, acc ds[i.val] w := by
  obtain ⟨d,hd,ha⟩ := h
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hd
  exact ⟨⟨i,by omega⟩,hi,he.symm ▸ ha⟩

theorem regular_mono_finite (v : DFA A) (e : DFA (PadPair A)) :
    regularColor v e → finiteColor v e := by
  rintro ⟨ds,hd⟩
  classical
  have pick (w : List A) : ∃ i : Fin (ds.length+1),
      acc v w → ∃ hi : i.val < ds.length, acc ds[i.val] w := by
    by_cases h : acc v w
    · obtain ⟨i,hi,ha⟩ := position_cover ds w (hd.1 w h)
      exact ⟨i,fun _ => ⟨hi,ha⟩⟩
    · exact ⟨0,fun hv => False.elim (h hv)⟩
  let f := fun w => Classical.choose (pick w)
  refine ⟨ds.length,f,?_⟩
  intro u w hu hw he eq
  obtain ⟨hi,ha⟩ := Classical.choose_spec (pick u) hu
  obtain ⟨hj,hb⟩ := Classical.choose_spec (pick w) hw
  have same' := congrArg (fun i : Fin (ds.length+1) => ds.getD i.val (universal A)) eq
  change ds.getD (f u).val (universal A) = ds.getD (f w).val (universal A) at same'
  have hi' : (f u).val < ds.length := hi
  have hj' : (f w).val < ds.length := hj
  have same : ds[(f u).val] = ds[(f w).val] := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi',List.getElem?_eq_getElem hj'] at same'
    exact same' 
  exact hd.2 _ (List.getElem_mem hi) u w hu hw ha (same.symm ▸ hb) he

theorem rc_upper (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :
    regularColor v e ↔ ∃ n, rcSearch a v e n = true :=
  (rcSearch_correct a v e).symm

theorem fc_upper (a : Table A) (v : DFA A) (e : DFA (PadPair A)) :
    finiteColor v e ↔ ∃ k, ∀ n, localColorValid a v e k n = true :=
  (fc_sigma_two a v e).symm

#print axioms bcl_sigma_one
#print axioms bcl_complement_pi_one
#print axioms finite_mono_bound
#print axioms regular_mono_finite
end Machines
