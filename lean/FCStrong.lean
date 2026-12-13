import FCNormalize
namespace FCNormalize
open Machines SerializedReductions RawScanners PrimDFA PrimWire FCComplete FCUniversalLift
set_option maxHeartbeats 1000000
def decoded (n : ℕ) : Input := (PrimParse.flatPair n).getD default
def tidy (n : ℕ) : ℕ := PrimSerialize.encodePair ((decoded n).1,wire (decoded n))

theorem tidy_pr : Primrec tidy := by
  have hd : Primrec decoded := Primrec.option_getD.comp PrimParse.flatPair_prim (Primrec.const _)
  exact PrimSerialize.encodePair_prim.comp ((Primrec.fst.comp hd).pair (wire_pr.comp hd))

theorem tidy_parse (n : ℕ) :
    NatCodec.interpretGraph (tidy n) = some (trimmed (decoded n)) :=
  NatCodec.graph_index_correct (trimmed (decoded n))

theorem decoded_exact (n : ℕ) (g : GraphImage)
    (h : NatCodec.interpretGraph n = some g) : parse (decoded n) = g := by
  rw [PrimClique.graph_parse] at h
  unfold decoded
  cases he : PrimParse.flatPair n with
  | none => simp [he] at h
  | some p => rw [he] at h; exact Option.some.inj h

/-- Outside the legal vertex domain the binary edge DFA recognizes nothing,
including malformed padded-convolution words. -/
theorem clean (p : Input) (w : List (PadPair Bool)) (h : acc (edge (trimmed p)) w) :
    ∃ x y, w = zipPad x y ∧ x.length = y.length ∧
      acc (vertex (trimmed p)) x ∧ acc (vertex (trimmed p)) y := by
  have hi := (exact_edge p w).mp h
  let d := filtered (parse p)
  have aux (u : List (PadPair Bool)) (q : d.S)
      (ha : (NoPadding.rejectPads d).out (u.foldl (NoPadding.rejectPads d).step (some q)) = true) :
      ∃ x y, u = zipPad x y ∧ x.length = y.length := by
    induction u generalizing q with
    | nil => exact ⟨[],[],by simp [zipPad],rfl⟩
    | cons a u ih =>
      obtain ⟨a,b⟩ := a
      rw [List.foldl_cons] at ha
      cases a <;> cases b
      · change (NoPadding.rejectPads d).out (u.foldl (NoPadding.rejectPads d).step none) = true at ha
        rw [NoPadding.fold_dead] at ha; contradiction
      · change (NoPadding.rejectPads d).out (u.foldl (NoPadding.rejectPads d).step none) = true at ha
        rw [NoPadding.fold_dead] at ha; contradiction
      · change (NoPadding.rejectPads d).out (u.foldl (NoPadding.rejectPads d).step none) = true at ha
        rw [NoPadding.fold_dead] at ha; contradiction
      · rename_i a b
        obtain ⟨x,y,rfl,hxy⟩ := ih (d.step q (a,b)) ha
        exact ⟨a::x,b::y,by simp [zipPad],by simp [hxy]⟩
  obtain ⟨x,y,rfl,hl⟩ := aux w d.init hi
  exact ⟨x,y,rfl,hl,((endpoints p x y).mp h).2.2⟩

theorem strict (r : ℕ) (hr : 2 ≤ r) :
    ∃ (index : ℕ → ℕ) (im : ℕ → GraphImage),
      Primrec index ∧
      (∀ e, NatCodec.interpretGraph (index e) = some (im e)) ∧
      (∀ e, Profile r e (im e)) ∧
      (∀ e w, acc (edge (im e)) w → ∃ x y, w = zipPad x y ∧ x.length = y.length ∧
        acc (vertex (im e)) x ∧ acc (vertex (im e)) y) ∧
      (∀ e, FCFIN.FIN e ↔ NatCodec.natFC (index e)) := by
  obtain ⟨index,im,hf,_,hp,hc,hi⟩ := reduction r hr
  have hh (e : ℕ) := normalize (decoded (index e)) r e
    (by rw [decoded_exact _ _ (hp e)]; exact hc e)
  refine ⟨tidy ∘ index,fun e => trimmed (decoded (index e)),tidy_pr.comp hf,fun _ => tidy_parse _,
     fun e => (hh e).1,fun _ => clean _,?_⟩
  intro e
  rw [hi]
  simp only [Function.comp_apply,NatCodec.natFC,hp,tidy_parse,Option.some.injEq,exists_eq_left']
  have he := (hh e).2
  rw [decoded_exact _ _ (hp e)] at he
  exact he.symm

end FCNormalize
#print axioms FCNormalize.strict
