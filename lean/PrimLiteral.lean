import PrimWire

namespace PrimLiteral
open PrimWire

def edge (w : List Nat) (q x : Nat) : Nat :=
  if w[q]? = some x then q+1 else w.length+1

def runRow (p : (Nat × List Nat) × Nat) : List Nat :=
  (List.range p.1.1).map (edge p.1.2 p.2)

def literal (p : Nat × List Nat) : Flat :=
  ⟨p.2.length+1,0,
    (List.range (p.2.length+2)).map (fun q => runRow (p,q)),
    (List.range (p.2.length+2)).map (fun q => q == p.2.length)⟩

theorem edge_prim : Primrec (fun p : List Nat × Nat × Nat => edge p.1 p.2.1 p.2.2) := by
  unfold edge
  exact Primrec.ite
    (Primrec.eq.comp (Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.option_some_iff.mpr (Primrec.snd.comp Primrec.snd)))
    (Primrec.succ.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.succ.comp (Primrec.list_length.comp Primrec.fst))

theorem runRow_prim : Primrec runRow := by
  unfold runRow
  apply Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
  exact (edge_prim.comp
    ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
      ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂

theorem literal_prim : Primrec literal := by
  unfold literal
  have hlen : Primrec (fun p : Nat × List Nat => p.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hrange : Primrec (fun p : Nat × List Nat => List.range (p.2.length+2)) :=
    Primrec.list_range.comp (Primrec.succ.comp (Primrec.succ.comp hlen))
  exact (Primrec.succ.comp hlen).pair ((Primrec.const 0).pair
    ((Primrec.list_map hrange runRow_prim.to₂).pair
      (Primrec.list_map hrange ((Primrec.beq.comp Primrec.snd (hlen.comp Primrec.fst)).to₂))))

theorem literal_start (a : Nat) (w : List Nat) : start (literal (a,w)) = 0 := by
  simp [start,literal]

theorem edge_bound (w : List Nat) (q x : Nat) : edge w q x ≤ w.length+1 := by
  unfold edge
  split
  · rename_i h
    have hh : q < w.length := List.getElem?_eq_some_iff.mp h |>.1
    omega
  · exact Nat.le_refl _

theorem literal_step (a : Nat) (w : List Nat) {q x : Nat} (hq : q ≤ w.length+1) (hx : x < a) :
    next (literal (a,w)) (q,x) = edge w q x := by
  have hq' : q < w.length+2 := by omega
  unfold next literal runRow
  dsimp only
  simp only [List.getElem?_map,List.getElem?_range hq',List.getElem?_range hx,Option.map_some,Option.getD_some]
  change ((List.range a).map (edge w q))[x]?.getD 0 % (w.length+2) = _
  rw [List.getElem?_map,List.getElem?_range hx]
  change edge w q x % (w.length+2) = edge w q x
  exact Nat.mod_eq_of_lt (by have h := edge_bound w q x; omega)

theorem literal_out (a : Nat) (w : List Nat) {q : Nat} (hq : q ≤ w.length+1) :
    (literal (a,w)).2.2.2[q]?.getD false = true ↔ q=w.length := by
  have hq' : q < w.length+2 := by omega
  simp [literal,List.getElem?_map,List.getElem?_range,hq']

theorem literal_run (a : Nat) (w x : List Nat) (q : Nat) (hq : q ≤ w.length+1)
    (hx : ∀ b ∈ x, b<a) :
    let q' := x.foldl (fun p c => next (literal (a,w)) (p,c)) q
    q' ≤ w.length+1 ∧ (q' = w.length ↔ q ≤ w.length ∧ x = w.drop q) := by
  induction x generalizing q with
  | nil =>
    simp only [List.foldl_nil]
    refine ⟨hq,?_⟩
    constructor
    · rintro rfl
      simp
    · rintro ⟨h,he⟩
      have hh := congrArg List.length he
      simp at hh
      omega
  | cons z x ih =>
    simp only [List.foldl_cons,literal_step a w hq (hx z List.mem_cons_self)]
    have hi := ih (edge w q z) (edge_bound _ _ _) (fun b hb => hx b (List.mem_cons_of_mem _ hb))
    refine ⟨hi.1,hi.2.trans ?_⟩
    by_cases h : w[q]? = some z
    · have hq₂ := (List.getElem?_eq_some_iff.mp h).1
      have hh : w.drop q = z :: w.drop (q+1) := by
        rw [List.drop_eq_getElem_cons hq₂,(List.getElem?_eq_some_iff.mp h).2]
      simp [edge,h,hh,show q+1 ≤ w.length by omega,show q ≤ w.length by omega]
    · have hn : z::x ≠ w.drop q := by
        intro h'
        apply h
        have hh := congrArg List.head? h'
        simpa [List.head?_drop] using hh.symm
      simp [edge,h,hn]

theorem literal_accept (a : Nat) (w x : List Nat) (hx : ∀ b ∈ x, b<a) :
    accept (literal (a,w),x) = true ↔ x=w := by
  unfold accept
  dsimp only
  rw [literal_start]
  have h := literal_run a w x 0 (by omega) hx
  rw [literal_out a w h.1, h.2]
  simp

open Machines

theorem alphaBound (a : Table A) (x : A) : alphabetIndex a x < a.values.length := by
  letI := a.eq
  letI : BEq A := instBEqOfDecidableEq
  letI : LawfulBEq A := inferInstance
  unfold alphabetIndex
  exact List.idxOf_lt_length (a.all x)

theorem alphaInjective (a : Table A) (x y : A)
    (h : alphabetIndex a x = alphabetIndex a y) : x = y := by
  letI := a.eq
  letI : BEq A := instBEqOfDecidableEq
  letI : LawfulBEq A := inferInstance
  have hx' := alphaBound a x
  have hy' := alphaBound a y
  have hx : a.values[alphabetIndex a x] = x := by
    apply eq_of_beq
    exact List.findIdx_getElem (p := (· == x)) (w := alphaBound a x)
  have hy : a.values[alphabetIndex a y] = y := by
    apply eq_of_beq
    exact List.findIdx_getElem (p := (· == y)) (w := alphaBound a y)
  have hh := congrArg (fun n => a.values[n]?) h
  change a.values[alphabetIndex a x]? = a.values[alphabetIndex a y]? at hh
  rw [List.getElem?_eq_getElem (alphaBound a x),List.getElem?_eq_getElem (alphaBound a y),hx,hy] at hh
  exact Option.some.inj hh

theorem mapAlpha_inj (a : Table A) {u v : List A}
    (h : u.map (alphabetIndex a) = v.map (alphabetIndex a)) : u=v := by
  induction u generalizing v with
  | nil => cases v with | nil => rfl | cons => simp at h
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      obtain ⟨hxy,hv⟩ := List.cons.inj (show alphabetIndex a x :: u.map (alphabetIndex a) =
        alphabetIndex a y :: v.map (alphabetIndex a) from h)
      rw [alphaInjective a x y hxy, ih hv]

def literalOver (a : Table A) (w : List A) : DFA A :=
  deserializeDFA a (asImage (literal (a.values.length,w.map (alphabetIndex a))))

theorem literalOver_correct (a : Table A) (w x : List A) :
    acc (literalOver a w) x ↔ x=w := by
  unfold literalOver
  rw [← accept_correct]
  change accept (literal (a.values.length,w.map (alphabetIndex a)),x.map (alphabetIndex a)) = true ↔ _
  rw [literal_accept]
  · exact ⟨mapAlpha_inj a,congrArg (List.map (alphabetIndex a))⟩
  · intro b hb
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact alphaBound a y

#print axioms literalOver_correct
#print axioms literal_prim
#print axioms literal_accept
end PrimLiteral
