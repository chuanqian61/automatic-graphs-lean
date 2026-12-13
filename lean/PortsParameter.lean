import PortsSelect

namespace PortsTrace
open Machines PortsRC
variable {A : Type}

/-- A one-way header checkpoint: after consuming any letter the run can
never return to the state immediately before the fourth data column. -/
def transient (d : DFA A) (s : d.S) :=
  ∀ a w, (a::w).foldl d.step s ≠ s

theorem distinct_letters {d : DFA A} {s t : d.S} {o x y : A}
    (hs : transient d s) (ho : d.step s o = t) (hxy : x ≠ y) :
    (s,o) ≠ (t,x) ∧ (s,o) ≠ (t,y) ∧ (t,x) ≠ (t,y) := by
  have hst : s ≠ t := fun h => hs o [] (ho.trans h.symm)
  exact ⟨fun h => hst (congrArg Prod.fst h),fun h => hst (congrArg Prod.fst h),
    fun h => hxy (congrArg Prod.snd h)⟩

theorem same_cut {d : DFA A} {s : d.S} (hs : transient d s)
    (q : d.S) (p p' r r' : List A)
    (hp : p.foldl d.step q = s) (hp' : p'.foldl d.step q = s)
    (e : p ++ r = p' ++ r') : r = r' := by
  induction p generalizing q p' with
  | nil =>
    cases p' with
    | nil => exact e
    | cons a l =>
      change q = s at hp
      subst q
      exact False.elim (hs a l hp')
  | cons b p ih =>
    cases p' with
    | nil =>
      change q = s at hp'
      subst q
      exact False.elim (hs b p hp)
    | cons a l =>
      obtain ⟨ha,ht⟩ := List.cons.inj e
      subst a
      exact ih _ _ hp hp' ht

theorem exponent {x y : A} (hxy : x ≠ y) (n m : Nat) (u v : List A)
    (he : List.replicate n x ++ y::u = List.replicate m x ++ y::v) :
    n = m := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => rfl
    | succ m =>
      rw [List.replicate_succ] at he
      exact False.elim (hxy (List.cons.inj he).1.symm)
  | succ n ih =>
    cases m with
    | zero =>
      rw [List.replicate_succ] at he
      exact False.elim (hxy (List.cons.inj he).1)
    | succ m =>
      rw [List.replicate_succ,List.replicate_succ] at he
      exact congrArg Nat.succ (ih _ (List.cons.inj he).2)

theorem single_parameter {d : DFA A} {s : d.S} {o x y : A}
    (hs : transient d s) (hxy : x ≠ y) {n m : Nat} {w : List A}
    (hn : selected d s o x y n w) (hm : selected d s o x y m w) : n = m := by
  obtain ⟨p,u,hp,rfl⟩ := hn
  obtain ⟨p',v,hp',he⟩ := hm
  simp only [List.append_assoc,piece,List.cons_append,List.nil_append] at he
  have e := same_cut hs _ _ _ _ _ hp hp' he
  exact exponent hxy _ _ _ _ (List.cons.inj e).2

/-- Every genuine marked block is selected at precisely its true exponent;
the zero exponent is included and the remaining suffix is unrestricted. -/
theorem order_exact (a : Table A) (d : DFA A) (s t : d.S) (o x y : A)
    (hs : transient d s) (ho : d.step s o = t) (hx : d.step t x = t) (hxy : x ≠ y)
    (p q : List A) (e b : Nat) (hp : p.foldl d.step d.init = s)
    (ha : acc d (p ++ piece o x y e ++ q)) :
    acc (filtered a d s t o x y b) (trace d d.init (p ++ piece o x y e ++ q)) ↔ b = e := by
  rw [filter_exact _ _ _ _ _ _ _ _ ho hx,erase]
  have hh : selected d s o x y e (p ++ piece o x y e ++ q) := ⟨p,q,hp,rfl⟩
  exact ⟨fun h => single_parameter hs hxy h.2.2 hh,fun h => h.symm ▸ ⟨rfl,ha,hh⟩⟩

#print axioms single_parameter
#print axioms order_exact
end PortsTrace
