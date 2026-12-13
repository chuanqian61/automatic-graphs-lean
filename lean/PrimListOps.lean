import Mathlib.Computability.Partrec

namespace PrimListOps

theorem all [Primcodable A] [Primcodable B] {xs : A → List B} {test : A → B → Bool}
    (hl : Primrec xs) (ht : Primrec₂ test) :
    Primrec (fun p => (xs p).all (test p)) := by
  have step : Primrec (fun t : A × B × Bool => bif test t.1 t.2.1 then t.2.2 else false) :=
    Primrec.cond (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd) (Primrec.const false)
  exact (Primrec.list_foldr hl (Primrec.const true) step.to₂).of_eq
    (fun p => by
      induction xs p with
      | nil => rfl
      | cons a l ih => rw [List.foldr_cons, List.all_cons, ih]; cases test p a <;> rfl)

theorem any [Primcodable A] [Primcodable B] {xs : A → List B} {test : A → B → Bool}
    (hl : Primrec xs) (ht : Primrec₂ test) :
    Primrec (fun p => (xs p).any (test p)) := by
  have step : Primrec (fun t : A × B × Bool => bif test t.1 t.2.1 then true else t.2.2) :=
    Primrec.cond (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.const true) (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr hl (Primrec.const false) step.to₂).of_eq
    (fun p => by
      induction xs p with
      | nil => rfl
      | cons a l ih => rw [List.foldr_cons, List.any_cons, ih]; cases test p a <;> rfl)

theorem filter [Primcodable A] [Primcodable B] {xs : A → List B} {test : A → B → Bool}
    (hl : Primrec xs) (ht : Primrec₂ test) :
    Primrec (fun p => (xs p).filter (test p)) := by
  have step : Primrec (fun t : A × B × List B =>
      bif test t.1 t.2.1 then t.2.1::t.2.2 else t.2.2) :=
    Primrec.cond (ht.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_foldr hl (Primrec.const []) step.to₂).of_eq
    (fun p => by induction xs p <;> simp [*,List.filter_cons])

end PrimListOps
