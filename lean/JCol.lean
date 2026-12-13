import JMotion
import RawClock
namespace JCol
open RawDegree JMotion RevTape Machines RawScanners
variable {Q G : Type}

theorem extpair {A B : Type} {u v : List (A × B)}
    (h : u.map Prod.fst=v.map Prod.fst) (k : u.map Prod.snd=v.map Prod.snd) : u=v := by
  induction u generalizing v with
  | nil => simp at h;exact h.symm
  | cons x xs ih =>
    cases v with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons,List.cons.injEq] at h k
      rw [Prod.ext h.1 k.1,ih h.2 k.2]

theorem match_cols (w : List (K Q G)) (a : Slot Q G) (x : R Q G) (hl : x.size=w.length+2) :
    w.map a=cols x ↔ fits a w x.payload.2 ∧
      w.map (fun i => (a i).2.2.2) = RawLevel.unary w.length x.tick := by
  have pair {A B : Type} (u v : List (A × B)) :
      u=v ↔ u.map Prod.fst=v.map Prod.fst ∧ u.map Prod.snd=v.map Prod.snd := by
    exact ⟨by rintro rfl; trivial,fun h => extpair h.1 h.2⟩
  rw [pair, pair _ ((cols x).map Prod.snd),pair _ (((cols x).map Prod.snd).map Prod.snd)]
  simp only [fits,cols,hl,Nat.add_sub_cancel,List.map_map,Function.comp_def,col,JTracks.pad,
    RawLevel.unary,and_assoc]

def dfa (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (src dst : Phase) :=
  conj (scanner q g m src dst)
    (preMap RawClock.tick (tr (fun z => z.2.2.2) Prod.fst Prod.snd))

theorem dfa_ok (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (src dst : Phase)
    (w : List (K Q G)) :
    acc (dfa q g m src dst) w ↔ ∃ u v, J m u v ∧ u.payload.1=src ∧ v.payload.1=dst ∧
      w.map Prod.fst=cols u ∧ w.map Prod.snd=cols v := by
  simp only [dfa,both,scanner_ok,preMap_ok,RawClock.tick_ok,List.length_map,List.map_map,Function.comp_def,tr]
  constructor
  · rintro ⟨⟨n,x,y,hw,hx,hy,fx,fy,hm⟩,k,hk,lo,hi⟩
    let u : R Q G := ⟨(src,x),k,w.length+2⟩
    let v : R Q G := ⟨(dst,y),k+1,w.length+2⟩
    exact ⟨u,v,⟨n,by change w.length+2=_;omega,rfl,rfl,by change k+1≤_;omega,hx,hy,hm⟩,
      rfl,rfl,(match_cols w _ u rfl).mpr ⟨fx,lo⟩,(match_cols w _ v rfl).mpr ⟨fy,hi⟩⟩
  · rintro ⟨u,v,⟨n,hu,hv,ht,hk,hx,hy,hm⟩,rfl,rfl,ea,eb⟩
    have hw : w.length=u.size-2 := by simpa [cols] using congrArg List.length ea
    obtain ⟨fx,lo⟩ := (match_cols w _ u (by omega)).mp ea
    obtain ⟨fy,hi⟩ := (match_cols w _ v (by omega)).mp eb
    exact ⟨⟨n,_,_,by omega,hx,hy,fx,fy,hm⟩,u.tick,by omega,lo,by rw [←ht];exact hi⟩
#print axioms dfa_ok
end JCol
