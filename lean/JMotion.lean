import JTracks
import RawStack
import RawLevel

namespace JMotion
open RawDegree RevTape Machines RawScanners JTracks RawLevel
variable {Q G : Type}

abbrev K (Q G : Type) := Column Q G × Column Q G
abbrev Slot (Q G : Type) := K Q G → Column Q G

def tr {A : Type} (f : Column Q G → A) (a b : Slot Q G) (k : K Q G) := (f (a k),f (b k))
def tape (a b : Slot Q G) := tr Prod.fst a b
def stack (a b : Slot Q G) := tr (fun c => c.2.1) a b
def level (a b : Slot Q G) := tr (fun c => c.2.2.1) a b

def fits (a : Slot Q G) (w : List (K Q G)) (x : Body Q G) :=
    w.map (fun z => (a z).1)=pad (Tape.encode x.state) w.length ∧
    w.map (fun z => (a z).2.1)=pad x.stack w.length ∧
    w.map (fun z => (a z).2.2.1)=RawLevel.unary w.length (2*x.level+4)

def grow (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (a b : Slot Q G) :=
  conj (preMap inc (level a b)) (someD (allLabels q g) (fun l =>
    conj (preMap (checkLabel q g m l) (tape a b)) (preMap (RawStack.push (allLabels q g) l) (stack a b))))

theorem grow_ok (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (a b : Slot Q G) (w : List (K Q G)) :
    acc (grow q g m a b) w ↔
    ∃ n x y, w.length=2*n+4 ∧ fit n x ∧ fit n y ∧ fits a w x ∧ fits b w y ∧ x.level<n ∧ Push m x y := by
  simp only [grow,both,preMap_ok,inc_ok,someD_ok,checkLabel_ok,RawStack.push_ok,
    List.length_map,List.map_map,Function.comp_def,level,tape,stack,tr]
  constructor
  · rintro ⟨⟨n,k,hk,le,re⟩,l,⟨s,t,hs,ht,ls,rs,hn,rfl⟩,v,hv,lv,rv⟩
    have hw : w.length=2*n+4 := by simpa [RawLevel.unary] using congrArg List.length le
    exact ⟨n,⟨s,v,k⟩,⟨t,label s::v,k+1⟩,hw,
      ⟨Nat.le_of_lt hk,by change v.length ≤ 2*n+4;omega,by simpa [←hw] using hs⟩,⟨hk,by simp;omega,by simpa [←hw] using ht⟩,
      ⟨ls,lv,by rw [hw];exact le⟩,⟨rs,rv,by rw [hw];exact re⟩,hk,hn,rfl,rfl⟩
  · rintro ⟨n,⟨s,v,k⟩,⟨t,u,j⟩,hw,⟨_,_,hs⟩,⟨_,h,ht⟩,⟨ls,lv,le⟩,⟨rs,rv,re⟩,hk,hn,hv,hj⟩
    simp only at hv hj
    subst u j
    rw [←hw] at hs ht h
    refine ⟨⟨n,k,hk,by rw [hw] at le;exact le,by rw [hw] at re;exact re⟩,label s,
      ⟨s,t,hs,ht,ls,rs,hn,rfl⟩,v,?_,lv,rv⟩
    exact h

def rest (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (check : Bool) :=
  conj (preMap equal (level Prod.fst Prod.snd)) (conj
    (preMap (stationary q g m check) (tape Prod.fst Prod.snd))
    (preMap (RawStack.same (allLabels q g)) (stack Prod.fst Prod.snd)))

theorem rest_ok (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (check : Bool) (w : List (K Q G)) :
    acc (rest q g m check) w ↔ ∃ n x, w.length=2*n+4 ∧ fit n x ∧
      fits Prod.fst w x ∧ fits Prod.snd w x ∧ x.level=n ∧ (check=true → Tape.next m x.state ≠ none) := by
  simp only [rest,both,preMap_ok,equal_ok,stationary_ok,RawStack.same_ok,
    List.length_map,List.map_map,Function.comp_def,level,tape,stack,tr]
  constructor
  · rintro ⟨⟨n,le,re⟩,⟨s,hs,ls,rs,h⟩,v,hv,lv,rv⟩
    have hw : w.length=2*n+4 := by simpa [RawLevel.unary] using congrArg List.length le
    exact ⟨n,⟨s,v,n⟩,hw,⟨Nat.le_refl _,by rwa [←hw],by rwa [←hw]⟩,
      ⟨ls,lv,by rw [hw];exact le⟩,⟨rs,rv,by rw [hw];exact re⟩,rfl,h⟩
  · rintro ⟨n,⟨s,v,k⟩,hw,⟨_,hv,hs⟩,⟨ls,lv,le⟩,⟨rs,rv,re⟩,hk,h⟩
    change k=n at hk
    subst k
    rw [←hw] at hs hv
    exact ⟨⟨n,by rw [hw] at le;exact le,by rw [hw] at re;exact re⟩,⟨s,hs,ls,rs,h⟩,v,hv,lv,rv⟩

def scanner (q : Table Q) (g : Table G) (m : Tape.Machine Q G) : Phase → Phase → DFA (K Q G)
  | .up,.up => grow q g m Prod.fst Prod.snd
  | .up,.a => rest q g m true
  | .a,.b | .b,.c | .c,.down => rest q g m false
  | .down,.down => grow q g m Prod.snd Prod.fst
  | _,_ => flag false

theorem scanner_ok (q : Table Q) (g : Table G) (m : Tape.Machine Q G)
    (src dst : Phase) (w : List (K Q G)) :
    acc (scanner q g m src dst) w ↔
    ∃ n x y, w.length=2*n+4 ∧ fit n x ∧ fit n y ∧ fits Prod.fst w x ∧ fits Prod.snd w y ∧
      Motion m n (src,x) (dst,y) := by
  constructor
  · intro h
    cases src <;> cases dst <;> simp only [scanner] at h
    all_goals try rw [flag_ok] at h;contradiction
    · obtain ⟨n,x,y,hw,hx,hy,fx,fy,hl,hp⟩ := (grow_ok ..).mp h
      exact ⟨n,x,y,hw,hx,hy,fx,fy,.go hl hp⟩
    · obtain ⟨n,x,hw,hx,fx,fy,hl,hp⟩ := (rest_ok ..).mp h
      exact ⟨n,x,x,hw,hx,hx,fx,fy,.enter hl (hp rfl)⟩
    · obtain ⟨n,x,hw,hx,fx,fy,hl,_⟩ := (rest_ok ..).mp h
      exact ⟨n,x,x,hw,hx,hx,fx,fy,.ab hl⟩
    · obtain ⟨n,x,hw,hx,fx,fy,hl,_⟩ := (rest_ok ..).mp h
      exact ⟨n,x,x,hw,hx,hx,fx,fy,.bc hl⟩
    · obtain ⟨n,x,hw,hx,fx,fy,hl,_⟩ := (rest_ok ..).mp h
      exact ⟨n,x,x,hw,hx,hx,fx,fy,.exit hl⟩
    · obtain ⟨n,x,y,hw,hx,hy,fx,fy,_,hp⟩ := (grow_ok ..).mp h
      exact ⟨n,y,x,hw,hy,hx,fy,fx,.pop hp⟩
  · rintro ⟨n,x,y,hw,hx,hy,fx,fy,h⟩
    cases h <;> rw [scanner]
    · exact (grow_ok ..).mpr ⟨n,_,_,hw,hx,hy,fx,fy,by assumption,by assumption⟩
    · exact (rest_ok ..).mpr ⟨n,_,hw,hx,fx,fy,by assumption,fun _ => by assumption⟩
    · exact (rest_ok ..).mpr ⟨n,_,hw,hx,fx,fy,by assumption,by simp⟩
    · exact (rest_ok ..).mpr ⟨n,_,hw,hx,fx,fy,by assumption,by simp⟩
    · exact (rest_ok ..).mpr ⟨n,_,hw,hx,fx,fy,by assumption,by simp⟩
    · rename_i hp
      have hl := hx.1
      rw [hp.2.2] at hl
      exact (grow_ok ..).mpr ⟨n,_,_,hw,hy,hx,fy,fx,hl,hp⟩
#print axioms scanner_ok
end JMotion
