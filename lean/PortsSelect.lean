import PortsFilter

/-! C2-34 marker selection with an actual DFA annotation. Rather than
require the unannotated omega letter to be unique, tag it by the
entering automaton state and require the alpha run to loop at one state.
This allows the first four source-one columns to be the same raw letter. -/
namespace PortsTrace
open Machines PortsRC
variable {A B : Type}

theorem trace_append (d : DFA A) (q : d.S) (xs ys : List A) :
    trace d q (xs ++ ys) = trace d q xs ++ trace d (xs.foldl d.step q) ys := by
  induction xs generalizing q <;> simp [trace, *]

theorem trace_loop (d : DFA A) (t : d.S) (x y : A) (n : Nat) (ys : List A)
    (h : d.step t x = t) :
    trace d t (List.replicate n x ++ y::ys) =
      List.replicate n (t,x) ++ (t,y)::trace d (d.step t y) ys := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,trace,h,ih]

def selected (d : DFA A) (s : d.S) (o x y : A) (n : Nat) (w : List A) :=
  ∃ p q, p.foldl d.step d.init = s ∧ w = p ++ piece o x y n ++ q

theorem locate (d : DFA A) (q s : d.S) (o : A) (p r : List (Mark d))
    (w : List A) (h : trace d q w = p ++ (s,o)::r) :
    (p.map Prod.snd).foldl d.step q = s := by
  induction p generalizing w q with
  | nil =>
    cases w with
    | nil => simp [trace] at h
    | cons a l => exact congrArg Prod.fst (List.cons.inj h).1
  | cons b p ih =>
    cases w with
    | nil => simp [trace] at h
    | cons a l =>
      obtain ⟨e,h'⟩ := List.cons.inj h
      subst b
      exact ih _ _ h'

theorem select_exact (d : DFA A) (s t : d.S) (o x y : A) (n : Nat) (w : List A)
    (hs : d.step s o = t) (ht : d.step t x = t) :
    (∃ p r, trace d d.init w = p ++ piece (s,o) (t,x) (t,y) n ++ r) ↔
    selected d s o x y n w := by
  constructor
  · rintro ⟨p,r,hw⟩
    refine ⟨p.map Prod.snd,r.map Prod.snd,?_,?_⟩
    · exact locate d d.init s o p _ w (by simpa only [List.append_assoc,piece,List.cons_append] using hw)
    · rw [← erase d d.init w,hw]
      simp [piece,List.map_replicate]
  · rintro ⟨p,q,hp,rfl⟩
    refine ⟨trace d d.init p,trace d (d.step t y) q,?_⟩
    simp only [piece,List.append_assoc,List.cons_append,List.nil_append]
    rw [trace_append, hp,trace,hs,trace_loop d t x y n q ht]

def filtered (a : Table A) (d : DFA A) (s t : d.S) (o x y : A) (n : Nat) :=
  byFactor (alphabet a d) (rule d) (s,o) (t,x) (t,y) n

theorem filter_exact (a : Table A) (d : DFA A) (s t : d.S) (o x y : A) (n : Nat)
    (hs : d.step s o = t) (ht : d.step t x = t) (u : List (Mark d)) :
    acc (filtered a d s t o x y n) u ↔
    u = trace d d.init (u.map Prod.snd) ∧ acc d (u.map Prod.snd) ∧
      selected d s o x y n (u.map Prod.snd) := by
  rw [filtered,byFactor_spec,local_spec]
  constructor
  · rintro ⟨⟨_,h,ha⟩,p,r,he⟩
    exact ⟨h,ha,(select_exact d s t o x y n _ hs ht).mp ⟨p,r,h.symm.trans he⟩⟩
  · rintro ⟨h,ha,hf⟩
    obtain ⟨p,r,he⟩ := (select_exact d s t o x y n _ hs ht).mpr hf
    refine ⟨⟨?_,h,ha⟩,p,r,h.trans he⟩
    have k := h.trans he
    rw [k]
    simp [piece]

theorem zipFst (u v : List B) (h : u.length = v.length) :
    (u.zip v).map Prod.fst = u ∧ (u.zip v).map Prod.snd = v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all
  | cons x u ih =>
    cases v with
    | nil => simp at h
    | cons y v =>
      obtain ⟨h1,h2⟩ := ih v (Nat.succ.inj h)
      simp [h1,h2]

theorem port_exact (b : Table B) (d : DFA (B × B)) (s t : d.S) (o x y : B × B) (n : Nat)
    (hs : d.step s o = t) (ht : d.step t x = t) (u v : List B) :
    port (filtered (prod b b) d s t o x y n) (src d) (dst d) u v ↔
    FixedBlocks.sameLengthEdge d u v ∧ selected d s o x y n (u.zip v) := by
  constructor
  · rintro ⟨w,hw,rfl,rfl⟩
    obtain ⟨_,ha,hf⟩ := (filter_exact _ _ _ _ _ _ _ _ hs ht w).mp hw
    unfold FixedBlocks.sameLengthEdge
    rw [reconstruct]
    exact ⟨⟨by simp,ha⟩,hf⟩
  · rintro ⟨⟨hl,ha⟩,hf⟩
    refine ⟨trace d d.init (u.zip v),(filter_exact _ _ _ _ _ _ _ _ hs ht _).mpr ?_,?_,?_⟩
    · rw [erase]
      exact ⟨rfl,ha,hf⟩
    · rw [show src d = Prod.fst ∘ Prod.snd from rfl,←List.map_map,erase]
      exact (zipFst _ _ hl).1
    · rw [show dst d = Prod.snd ∘ Prod.snd from rfl,←List.map_map,erase]
      exact (zipFst _ _ hl).2

theorem fixed_ports (b : Table B) (d : DFA (B × B)) (s t : d.S) (o x y : B × B) (n : Nat)
    (hs : d.step s o = t) (ht : d.step t x = t) :
    regularColor (filtered (prod b b) d s t o x y n) (arcs b (src d) (dst d)) ↔
    ∃ cs, cover (universal B) (fun u v => FixedBlocks.sameLengthEdge d u v ∧
      selected d s o x y n (u.zip v)) cs := by
  rw [arcs_iff (alphabet (prod b b) d)]
  have he : port (filtered (prod b b) d s t o x y n) (src d) (dst d) =
      fun u v => FixedBlocks.sameLengthEdge d u v ∧ selected d s o x y n (u.zip v) := by
    funext u v
    exact propext (port_exact b d s t o x y n hs ht u v)
  rw [he]

#print axioms select_exact
#print axioms fixed_ports
end PortsTrace
