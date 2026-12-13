import WideDecode
import RawGrammar
namespace FixedSource
open RevTape A07Standard Machines RawDegree RawAssembly RawGrammar
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet) (a : Table (Sym Q))

def endTest := cat (TapePatterns.wordDFA a (lead S))
  (cat (repeated a (alpha S true))
    (cat (repeated a (beta true)) (TapePatterns.wordDFA a [beta true,.stop])))

theorem endTest_ok (x : List (Sym Q)) :
    acc (endTest S a) x ↔ ∃ r, anyZ S r ∧ x=row r := by
  simp only [endTest,cat_ok,repeated_ok,TapePatterns.exactWord]
  constructor
  · rintro ⟨_,_,rfl,rfl,_,_,rfl,⟨b,rfl⟩,_,_,rfl,⟨z,rfl⟩,rfl⟩
    refine ⟨_,⟨b,z,rfl⟩,?_⟩
    simp only [wide_terminal,terminal,finalBody,List.replicate_add z 1,List.append_assoc]
    rfl
  · rintro ⟨_,⟨b,z,rfl⟩,rfl⟩
    rw [wide_terminal,terminal,finalBody,List.replicate_add z 1]
    simp only [List.append_assoc]
    exact ⟨_,_,rfl,rfl,_,_,rfl,⟨b,rfl⟩,_,_,rfl,⟨z,rfl⟩,rfl⟩

theorem endTest_weak (r : Row Q) (g : weak r) :
    acc (endTest S a) (row r) ↔ anyZ S r := by
  rw [endTest_ok]
  constructor
  · rintro ⟨u,h,he⟩
    exact (weak_inj g (anyZ_weak S h) he).symm ▸ h
  · exact fun h => ⟨_,h,rfl⟩

theorem merge_rows (x y : List (Sym Q)) :
    runs (merged S a) x y ↔ ∃ u v w,
      anyZ S u ∧ anyZ S v ∧ anyZ S w ∧ w.payload=u.payload ∧ w.size=u.size+v.size ∧
      x=row u++row v ∧ y=row w := by
  rw [runs,merger_exact]
  constructor
  · rintro ⟨b,z,c,t,rfl,rfl⟩
    refine ⟨_,_,_,⟨b,z,rfl⟩,⟨c,t,rfl⟩,⟨b,z+(terminal S c t).length,rfl⟩,rfl,?_,?_,?_⟩
    · simp only [wide,terminal_length];omega
    · rw [wide_terminal,wide_terminal]
    · rw [wide_terminal]
  · rintro ⟨_,_,_,⟨b,z,rfl⟩,⟨c,t,rfl⟩,⟨e,k,rfl⟩,hp,hs,rfl,rfl⟩
    have hb : e=b := injective S (congrArg (fun x => x.2.state) hp)
    subst e
    simp only [wide] at hs
    refine ⟨b,z,c,t,by rw [wide_terminal,wide_terminal],?_⟩
    rw [wide_terminal,terminal_length,show k = z+(c+t+7) by omega]

theorem Batch.snoc {T : FoldedTape.Source Q TapeAlphabet} {xs ys : List (Row Q)} (h : Batch T xs ys)
    {u v w : Row Q} (hu : anyZ T u) (hv : anyZ T v) (hw : anyZ T w)
    (hp : w.payload=u.payload) (he : w.size=u.size+v.size) :
    Batch T (xs++[u,v]) (ys++[w]) := by
  induction h with
  | nil => exact .cons hu hv hw hp he .nil
  | cons a b c p e _ ih => exact .cons a b c p e ih

theorem batch_ok (x y : List (Sym Q)) :
    runs (star (merged S a)) x y ↔ ∃ xs ys, Batch S xs ys ∧
      x=xs.flatMap row ∧ y=ys.flatMap row := by
  constructor
  · rintro ⟨l,h,rfl,rfl⟩
    rw [star_ok] at h
    induction h with
    | nil => exact ⟨[],[],.nil,rfl,rfl⟩
    | @snoc _ _ _ _ hb ih =>
      obtain ⟨xs,ys,hh,hx,hy⟩ := ih
      obtain ⟨u,v,w,hu,hv,hw,hp,he,tx,ty⟩ := (merge_rows S a _ _).mp ⟨_,hb,rfl,rfl⟩
      exact ⟨_,_,hh.snoc hu hv hw hp he,by simp [hx,tx],by simp [hy,ty]⟩
  · rintro ⟨_,_,h,rfl,rfl⟩
    induction h with
    | nil => exact ⟨[],(star_ok _ _).mpr .nil,rfl,rfl⟩
    | @cons u v w xs ys hu hv hw ht he _ ih =>
      obtain ⟨p,hp,px,py⟩ := ih
      obtain ⟨q,hq,qx,qy⟩ := (merge_rows S a _ _).mpr ⟨u,v,w,hu,hv,hw,ht,he,rfl,rfl⟩
      have hn : q≠[] := by intro e; simp [e,RawDegree.row] at qx
      exact ⟨_,(star_ok _ _).mpr (star_prepend _ hq hn ((star_ok _ _).mp hp)),
        by simp [px,qx],by simp [py,qy]⟩

#print axioms endTest_weak
#print axioms batch_ok
end FixedSource
