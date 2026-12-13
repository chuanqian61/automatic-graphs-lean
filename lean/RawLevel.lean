import RawEnds
import RawGrammar

/-! Synchronous scanner for D=2*l+4 at even width 2*n+4:
equal at capacity or grow by exactly two. -/
namespace RawLevel
open Machines RawAssembly RawEnds
abbrev A := Bool × Bool
def ab : Table A := prod boolTable boolTable

def unary (W v : Nat) := (List.range W).map (fun i => decide (i<v))

def twice (x : A) := star (TapePatterns.wordDFA ab [x,x])
def yes : A := (true,true)
def no : A := (false,false)
def extra : A := (false,true)
def equal := cat (twice yes) (TapePatterns.wordDFA ab (List.replicate 4 yes))
def inc := cat equal (cat (TapePatterns.wordDFA ab [extra,extra]) (twice no))

def solid (n : Nat) := List.replicate (2*n+4) yes
def ramp (k l : Nat) := solid k ++ [extra,extra] ++ List.replicate (2*l) no

theorem eq_shape (w : List A) : acc equal w ↔ ∃ n, w=solid n := by
  simp only [equal,twice,cat_ok,doubles,TapePatterns.exactWord]
  constructor
  · rintro ⟨_,_,rfl,⟨n,rfl⟩,rfl⟩
    exact ⟨n,by rw [solid,rep_add]⟩
  · rintro ⟨n,rfl⟩
    rw [solid,rep_add]
    exact ⟨_,_,rfl,⟨n,rfl⟩,rfl⟩

theorem inc_shape (w : List A) : acc inc w ↔ ∃ k l, w=ramp k l := by
  simp only [inc,twice,cat_ok,eq_shape,doubles,TapePatterns.exactWord]
  constructor
  · rintro ⟨_,_,rfl,⟨k,rfl⟩,_,_,rfl,rfl,⟨l,rfl⟩⟩
    exact ⟨k,l,by simp [ramp]⟩
  · rintro ⟨k,l,rfl⟩
    rw [ramp,List.append_assoc]
    exact ⟨_,_,rfl,⟨k,rfl⟩,_,_,rfl,rfl,⟨l,rfl⟩⟩

theorem projections (u v : List A)
    (h : u.map Prod.fst = v.map Prod.fst) (g : u.map Prod.snd = v.map Prod.snd) : u=v := by
  rw [←RawGrammar.zip_eq u,h,g,RawGrammar.zip_eq]

theorem full (n : Nat) :
    (solid n).map Prod.fst = unary (2*n+4) (2*n+4) ∧
    (solid n).map Prod.snd = unary (2*n+4) (2*n+4) := by
  simp [solid,unary,RawOverlap.unary_width _ _ (Nat.le_refl _),List.map_replicate,yes]

theorem higher (k l n : Nat) (hn : n=k+1+l) :
    (ramp k l).map Prod.fst = unary (2*n+4) (2*k+4) ∧
    (ramp k l).map Prod.snd = unary (2*n+4) (2*(k+1)+4) := by
  rw [unary,unary,RawOverlap.unary_width _ _ (by omega),RawOverlap.unary_width _ _ (by omega),
    show 2*n+4-(2*k+4)=2+2*l by omega,show 2*n+4-(2*(k+1)+4)=2*l by omega,
    show 2*(k+1)+4=2*k+4+2 by omega,rep_add 2,rep_add (2*k+4)]
  simp [ramp,solid,yes,no,extra,List.map_replicate,List.append_assoc]

theorem equal_ok (w : List A) : acc equal w ↔
    ∃ n, w.map Prod.fst = unary (2*n+4) (2*n+4) ∧
      w.map Prod.snd = unary (2*n+4) (2*n+4) := by
  rw [eq_shape]
  constructor
  · rintro ⟨n,rfl⟩;exact ⟨n,full n⟩
  · rintro ⟨n,h,g⟩
    exact ⟨n,projections _ _ (h.trans (full n).1.symm) (g.trans (full n).2.symm)⟩

theorem inc_ok (w : List A) : acc inc w ↔
    ∃ n k, k<n ∧ w.map Prod.fst = unary (2*n+4) (2*k+4) ∧
      w.map Prod.snd = unary (2*n+4) (2*(k+1)+4) := by
  rw [inc_shape]
  constructor
  · rintro ⟨k,l,rfl⟩
    exact ⟨k+1+l,k,by omega,higher k l _ rfl⟩
  · rintro ⟨n,k,h,hu,hv⟩
    have hh := higher k (n-(k+1)) n (by omega)
    exact ⟨k,_,projections _ _ (hu.trans hh.1.symm) (hv.trans hh.2.symm)⟩

#print axioms equal_ok
#print axioms inc_ok
end RawLevel
