import FCFixedOrdinary

namespace FCPaint
open Machines SerializedReductions FCComplete PrimFiniteColor
set_option maxHeartbeats 700000
abbrev Arg := Flat × Flat × ℕ × ℕ

def choices (p : Arg) : List (List ℕ) :=
  let l := domain (p.1,p.2.2.2)
  (PrimRowWidth.payload (p.2.2.1+1,l.length)).filter (fun xs =>
    colorCheck ⟨p.2.1,p.2.2.1,l,xs⟩)

theorem choices_prim : Primrec choices := by
  unfold choices
  let l := domain ∘ (fun p : Arg => (p.1,p.2.2.2))
  have hL : Primrec l := domain_prim.comp (Primrec.fst.pair
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hk : Primrec (fun p : Arg => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact PrimListOps.filter
    (PrimRowWidth.payload_prim.comp ((Primrec.succ.comp hk).pair (Primrec.list_length.comp hL)))
    (colorCheck_prim.comp (((Primrec.fst.comp Primrec.snd).comp Primrec.fst).pair
      ((hk.comp Primrec.fst).pair ((hL.comp Primrec.fst).pair Primrec.snd)))).to₂

def selected (p : Arg) := (choices p).head?.getD []

theorem selected_prim : Primrec selected :=
  Primrec.option_getD.comp (Primrec.list_head?.comp choices_prim) (Primrec.const [])

theorem checked (v e : Flat) (k n : ℕ) (h : valid (v,e,k,n) = true) :
    colorCheck (e,k,domain (v,n),selected (v,e,k,n)) = true := by
  obtain ⟨x,hx,hc⟩ := List.any_eq_true.mp h
  have hm : x ∈ choices (v,e,k,n) := List.mem_filter.mpr ⟨hx,hc⟩
  have hs : selected (v,e,k,n) ∈ choices (v,e,k,n) := by
    unfold selected
    cases hh : choices (v,e,k,n) with
    | nil => rw [hh] at hm; contradiction
    | cons a l => simp
  exact (List.mem_filter.mp hs).2

abbrev Data := Flat × Flat × ℕ × Word

def paint (p : Data) :=
  assignment (p.2.2.1,domain (p.1,p.2.2.2.length),
    selected (p.1,p.2.1,p.2.2.1,p.2.2.2.length)) p.2.2.2

theorem paint_prim : Primrec paint := by
  have hu : Primrec (fun p : Data => p.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hn := Primrec.list_length.comp hu
  have hk : Primrec (fun p : Data => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  exact assignment_prim.comp (hk.pair ((domain_prim.comp (Primrec.fst.pair hn)).pair
    (selected_prim.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (hk.pair hn)))))) hu

/-- Uniform primitive recursive coloring when a valid positive bound is supplied. -/
def color (v e : Flat) (k : ℕ) (w : Word) : Fin (k+1) :=
  ⟨paint (v,e,k,w),Nat.mod_lt _ (Nat.succ_pos k)⟩

theorem proper (g : GraphImage) (k : ℕ)
    (length : ∀ x y, acc (vertex g) x → acc (vertex g) y →
      acc (edge g) (zipPad x y) → x.length = y.length)
    (h : Proper g (k+1)) :
    properColor (vertex g) (edge g)
       (color (PrimWire.fromImage g.vertices) (PrimWire.fromImage g.edges) k) := by
  let v := PrimWire.fromImage g.vertices
  let e := PrimWire.fromImage g.edges
  have h0 : ∀ n, valid (v,e,k,n) = true := by
    intro n
    exact (valid_correct v e k n).mpr ((finite_color_compact boolTable _ _ k).mpr h n)
  intro x y hx hy he hEq
  have hl := length _ _ hx hy he
  have cx := (domain_correct v x.length x).mpr ⟨le_rfl,hx⟩
  have cy := (domain_correct v x.length y).mpr ⟨le_of_eq hl.symm,hy⟩
  have hc := checked v e k x.length (h0 _)
  simp only [colorCheck,List.all_eq_true, Bool.or_eq_true,Bool.not_eq_true',
    decide_eq_true_eq] at hc
  have z := hc x cx y cy
  rw [(PrimConvolution.edge_correct e x y).mpr he] at z
  apply z.resolve_left Bool.noConfusion
  have hv := congrArg Fin.val hEq
  change paint (v,e,k,x) = paint (v,e,k,y) at hv
  unfold paint at hv
  dsimp only at hv
  rw [←hl] at hv
  exact hv

theorem equivalence (g : GraphImage)
    (length : ∀ x y, acc (vertex g) x → acc (vertex g) y →
      acc (edge g) (zipPad x y) → x.length = y.length) (k : ℕ) :
    Proper g (k+1) ↔ ∃ c : Word → Fin (k+1),
      Primrec (fun x => (c x).val) ∧ properColor (vertex g) (edge g) c := by
  constructor
  · intro h
    exact ⟨_,paint_prim.comp ((Primrec.const _).pair ((Primrec.const _).pair
      ((Primrec.const k).pair Primrec.id))),proper g k length h⟩
  · rintro ⟨c,_,hc⟩
    exact ⟨c,hc⟩

theorem finite_iff_computable (g : GraphImage)
    (length : ∀ x y, acc (vertex g) x → acc (vertex g) y →
      acc (edge g) (zipPad x y) → x.length = y.length) :
    finiteColor (vertex g) (edge g) ↔ ∃ k, ∃ c : Word → Fin (k+1),
      Computable (fun x => (c x).val) ∧ properColor (vertex g) (edge g) c := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨c,hc,he⟩ := (equivalence g length k).mp h
    exact ⟨k,c,hc.to_comp,he⟩
  · rintro ⟨k,c,_,hc⟩
    exact ⟨k,c,hc⟩

#print axioms equivalence
#print axioms finite_iff_computable
end FCPaint
