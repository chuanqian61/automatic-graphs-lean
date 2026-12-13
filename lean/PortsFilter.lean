import PortsForest
import TapePatterns

namespace PortsRC
open Machines PortsTrace RawAssembly
variable {A B : Type}

def pairMap (f g : A → B) (p : PadPair A) : PadPair B := (p.1.map f,p.2.map g)

theorem zip_map (f g : A → B) (x y : List A) :
    (zipPad x y).map (pairMap f g) = zipPad (x.map f) (y.map g) := by
  induction x generalizing y with
  | nil =>
    induction y with
    | nil => simp [zipPad]
    | cons y ys ih => simp only [zipPad,List.map_cons,ih,pairMap,Option.map_none,Option.map_some,List.map_nil] <;> rfl
  | cons x xs ih =>
    cases y <;> simp only [zipPad,List.map_cons,ih,pairMap,Option.map_none,Option.map_some,List.map_nil] <;> rfl

def arcs (b : Table B) (s r : A → B) : DFA (PadPair A) :=
  either (pull (pairMap r s) (eqDFA b)) (pull (pairMap s r) (eqDFA b))

theorem arcs_spec (b : Table B) (s r : A → B) (u v : List A) :
    acc (arcs b s r) (zipPad u v) ↔ line s r u v ∨ line s r v u := by
  simp only [arcs,either_ok,pull_spec,zip_map,eqDFA_zip,line]
  exact or_congr Iff.rfl eq_comm

theorem arcs_iff (a : Table A) (b : Table B) (d : DFA A) (s r : A → B) :
    regularColor d (arcs b s r) ↔ ∃ cs, cover (universal B) (port d s r) cs :=
  (relates d _ (line s r) (fun u v _ _ => arcs_spec b s r u v)).trans (equivalence a b d s r)

def piece (o x y : A) (k : Nat) := o :: (List.replicate k x ++ [y])

def factor (a : Table A) (pat : List A) :=
  cat (universal A) (cat (TapePatterns.wordDFA a pat) (universal A))

theorem factor_spec (a : Table A) (pat w : List A) :
    acc (factor a pat) w ↔ ∃ x y, w = x ++ pat ++ y := by
  simp only [factor,cat_ok,TapePatterns.exactWord]
  constructor
  · rintro ⟨x,z,h,_,p,y,hz,rfl,_⟩
    exact ⟨x,y,by rw [h,hz,List.append_assoc]⟩
  · rintro ⟨x,y,h⟩
    exact ⟨x,pat++y,by simpa [List.append_assoc] using h,rfl,pat,y,rfl,rfl,rfl⟩

def byFactor (a : Table A) (t : LocalRule A) (o x y : A) (k : Nat) :=
  conj (machine a t) (factor a (piece o x y k))

theorem byFactor_spec (a : Table A) (t : LocalRule A) (o x y : A) (k : Nat) (w : List A) :
    acc (byFactor a t o x y k) w ↔
      localWord t w ∧ ∃ p q, w = p ++ piece o x y k ++ q := by
  rw [byFactor,both,machine_spec,factor_spec]

theorem filtered_equivalence (a : Table A) (b : Table B) (t : LocalRule A)
    (s r : A → B) (o x y : A) (k : Nat) :
    regularColor (byFactor a t o x y k) (arcs b s r) ↔
    ∃ cs, cover (universal B) (fun u v =>
      ∃ w, (localWord t w ∧ ∃ p q, w = p ++ piece o x y k ++ q) ∧
      w.map s = u ∧ w.map r = v) cs := by
  rw [arcs_iff a]
  unfold port
  simp only [byFactor_spec]

theorem filter_inj (a : Table A) (t : LocalRule A) (s : A → B) (o x y : A) (k : Nat)
    (h : faithful (machine a t) s) : faithful (byFactor a t o x y k) s :=
  fun u v hu hv => h u v ((both ..).mp hu).1 ((both ..).mp hv).1

#print axioms arcs_iff
#print axioms filtered_equivalence
end PortsRC
