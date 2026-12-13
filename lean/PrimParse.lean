import PrimCodec

namespace PrimParse
open NatCodec
abbrev Bits := List Bool

def count0 (l : Bits) : Option (Nat × Bits) :=
  l.rec none (fun b rest r => if b then r.map (fun x => (x.1+1,x.2)) else some (0,rest))

theorem count_formula (n : Nat) (l : Bits) :
    count n l = (count0 l).map (fun x => (n+x.1,x.2)) := by
  induction l generalizing n with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [count,count0]
    · rw [count, ih]
      change _ = ((count0 l).map (fun x => (x.1+1,x.2))).map _
      cases count0 l with
      | none => rfl
      | some x => simp [Nat.add_comm, Nat.add_left_comm]

theorem count0_prim : Primrec count0 := by
  unfold count0
  have step : Primrec (fun d : Bits × Bool × Bits × Option (Nat × Bits) =>
      if d.2.1 then d.2.2.2.map (fun x => (x.1+1,x.2)) else some (0,d.2.2.1)) := by
    apply Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
    · exact Primrec.option_map (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)).to₂
    · exact Primrec.option_some.comp ((Primrec.const 0).pair
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_rec Primrec.id (Primrec.const none) step.to₂

theorem natGet : Primrec NatCodec.nat.get :=
  count0_prim.of_eq (fun l => by
    change count0 l = count 0 l
    rw [count_formula]
    cases count0 l <;> simp)

theorem boolGet : Primrec NatCodec.bool.get := by
  apply (Primrec.option_map Primrec.list_head?
    (Primrec.snd.pair (Primrec.list_tail.comp Primrec.fst)).to₂).of_eq
  intro l
  cases l <;> rfl

theorem prodGet [Primcodable A] [Primcodable B] (a : Codec A) (b : Codec B)
    (ha : Primrec a.get) (hb : Primrec b.get) : Primrec (prod a b).get := by
  unfold prod
  apply Primrec.option_bind ha
  have aux : Primrec (fun p : Bits × A × Bits =>
      (b.get p.2.2).map (fun q => ((p.2.1,q.1),q.2))) := by
    apply Primrec.option_map (hb.comp (Primrec.snd.comp Primrec.snd))
    exact (Primrec.pair ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
      (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)).to₂
  refine Primrec₂.of_eq aux.to₂ ?_
  rintro _ ⟨x,l⟩
  cases he : b.get l <;> simp [he]

def consume (a : Codec A) (s : Option (List A × Bits)) : Option (List A × Bits) :=
  s.bind (fun (xs,w) => (a.get w).map (fun (x,t) => (x::xs,t)))

theorem consume_prim [Primcodable A] (a : Codec A) (ha : Primrec a.get) :
    Primrec (consume a) := by
  unfold consume
  apply Primrec.option_bind Primrec.id
  have aux : Primrec (fun p : Option (List A × Bits) × List A × Bits =>
    (a.get p.2.2).map (fun q => (q.1 :: p.2.1,q.2))) := by
    apply Primrec.option_map (ha.comp (Primrec.snd.comp Primrec.snd))
    exact ((Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))).pair (Primrec.snd.comp Primrec.snd)).to₂
  exact aux.to₂

theorem consume_iter (a : Codec A) (n : Nat) (xs : List A) (w : Bits) :
    (consume a)^[n] (some (xs,w)) =
      (listBody a n w).map (fun q => (q.1.reverse ++ xs,q.2)) := by
  induction n generalizing xs w with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    cases h : a.get w with
    | none =>
      have hn (j : Nat) : (consume a)^[j] none = none := by
        induction j with
        | zero => rfl
        | succ j hj => rw [Function.iterate_succ_apply',hj]; rfl
      have hh : consume a (some (xs,w)) = none := by simp [consume,h]
      rw [hh, hn, listBody, h]
      rfl
    | some q =>
      obtain ⟨y,s⟩ := q
      have hh : consume a (some (xs,w)) = some (y::xs,s) := by simp [consume,h]
      rw [hh,ih,listBody,h]
      cases hp : listBody a n s with
      | none => simp [hp]
      | some res =>
        obtain ⟨z,t⟩ := res
        simp [hp,List.append_assoc]

theorem listBody_prim [Primcodable A] (a : Codec A) (ha : Primrec a.get) :
    Primrec₂ (listBody a) := by
  have h : Primrec (fun p : Nat × Bits => (consume a)^[p.1] (some ([],p.2))) :=
    Primrec.nat_iterate Primrec.fst
      (Primrec.option_some.comp ((Primrec.const []).pair Primrec.snd))
      ((consume_prim a ha).comp Primrec.snd).to₂
  have aux : Primrec (fun p : Nat × Bits =>
      ((consume a)^[p.1] (some ([],p.2))).map (fun q => (q.1.reverse,q.2))) :=
    Primrec.option_map h ((Primrec.list_reverse.comp (Primrec.fst.comp Primrec.snd)).pair
      (Primrec.snd.comp Primrec.snd)).to₂
  have exactAux : Primrec (fun p : Nat × Bits => listBody a p.1 p.2) :=
    aux.of_eq (fun p => by
      rw [consume_iter]
      cases hq : listBody a p.1 p.2 <;> simp)
  exact exactAux.to₂

theorem listGet [Primcodable A] (a : Codec A) (ha : Primrec a.get) :
    Primrec (NatCodec.list a).get := by
  unfold NatCodec.list
  apply Primrec.option_bind natGet
  exact ((listBody_prim a ha).comp (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).to₂

end PrimParse

namespace PrimParse

open NatCodec

abbrev Flat := Nat × Nat × List (List Nat) × List Bool

def flatCodec : Codec Flat :=
  prod NatCodec.nat (prod NatCodec.nat
    (prod (NatCodec.list (NatCodec.list NatCodec.nat)) (NatCodec.list NatCodec.bool)))

theorem flatGet : Primrec flatCodec.get :=
  prodGet _ _ natGet <| prodGet _ _ natGet <| prodGet _ _
    (listGet _ (listGet _ natGet)) (listGet _ boolGet)

theorem interpret_prim [Primcodable A] (a : Codec A) (ha : Primrec a.get) :
    Primrec (interpret a) := by
  unfold interpret
  apply Primrec.option_bind PrimCodec.unpack_prim
  have aux : Primrec (fun p : Nat × Bits =>
    (a.get p.2).bind (fun (x,l) => if l.isEmpty then some x else none)) := by
    apply Primrec.option_bind (ha.comp Primrec.snd)
    have pred : PrimrecPred (fun v : (Nat × Bits) × A × Bits => v.2.2.length = 0) :=
      Primrec.eq.comp (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const 0)
    have h : Primrec (fun v : (Nat × Bits) × A × Bits =>
        if v.2.2.length = 0 then some v.2.1 else none) :=
      Primrec.ite pred (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const none)
    apply Primrec₂.of_eq h.to₂
    rintro _ ⟨x,l⟩
    cases l <;> rfl
  exact aux.to₂

def flatPair (n : Nat) : Option (Flat × Flat) := interpret (prod flatCodec flatCodec) n
def toImage (x : Flat) : Machines.DFAImage := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2⟩

theorem flatPair_prim : Primrec flatPair :=
  interpret_prim _ (prodGet _ _ flatGet flatGet)

theorem flatPair_correct (n : Nat) :
    (flatPair n).map (fun (a,b) => (toImage a,toImage b)) =
      interpret (prod image image) n := by
  unfold flatPair interpret
  cases h : unpack n with
  | none => rfl
  | some xs =>
    have hget : image.get = fun l =>
        (flatCodec.get l).map (fun (x,y) => (toImage x,y)) := rfl
    simp only [Option.some_bind, prod, hget]
    cases hv : flatCodec.get xs with
    | none => simp [hv]
    | some v =>
      obtain ⟨v,l⟩ := v
      cases he : flatCodec.get l with
      | none => simp [hv,he]
      | some e =>
        obtain ⟨e,t⟩ := e
        cases t <;> simp [hv,he]

end PrimParse
