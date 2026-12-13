import WideDecode

namespace FixedSource
open A07Standard RevTape RawDegree LinearDegree
variable {Q : Type} {S : FoldedTape.Source Q TapeAlphabet}

theorem anyZ_last {x : Row Q} (h : anyZ S x) : x.size=x.tick+2 := by
  obtain ⟨b,z,rfl⟩ := h; rfl

theorem Batch.det {u v w : List (Row Q)} (a : Batch S u v) (b : Batch S u w) : v=w := by
  induction a generalizing w with
  | nil => cases b; rfl
  | @cons x y z xs ys _ _ hz hp he _ ih =>
    cases b with
    | @cons _ _ t _ _ _ _ hw ht hw' h =>
      have ez : z = t := by
        have := anyZ_last hz
        have := anyZ_last hw
        cases z; cases t
        simp only [History.Row.mk.injEq] at *
        exact ⟨hp.trans ht.symm, by omega, by omega⟩
      rw [ez,ih h]

theorem firstAnyZ {xs ys : List (Row Q)} {x y : Row Q} {us vs : List (Row Q)}
    (hz : anyZ S x) (hw : anyZ S y) (hx : ∀ r ∈ xs, ¬anyZ S r) (hy : ∀ r ∈ ys, ¬anyZ S r)
    (he : xs++x::us=ys++y::vs) : xs=ys ∧ x=y ∧ us=vs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => exact ⟨rfl,List.cons.inj he⟩
    | cons b bs => exact False.elim (hy b List.mem_cons_self ((List.cons.inj he).1 ▸ hz))
  | cons a xs ih =>
    cases ys with
    | nil => exact False.elim (hx a List.mem_cons_self ((List.cons.inj he).1.symm ▸ hw))
    | cons b bs =>
      obtain ⟨e,f⟩ := List.cons.inj he
      obtain ⟨g,k⟩ := ih (ys:=bs) (fun _ hm => hx _ (List.mem_cons_of_mem _ hm))
        (fun _ hm => hy _ (List.mem_cons_of_mem _ hm)) f
      exact ⟨by rw [e,g],k⟩

theorem WideMerge.det {b c : ℕ} {x y z : LayoutQ Q}
    (h : WideMerge S b x y) (k : WideMerge S c x z) : y=z := by
  cases h with
  | pack a u z t xs ys ts bs hu hz ht hp j b =>
    generalize he : (⟨a,(u::xs)++z::t::ts,0⟩ : LayoutQ Q) = x' at k
    cases k with
    | pack a' u' z' t' xs' ys' ts' bs' hu' hz' ht' hp' j' b' =>
      obtain ⟨rfl,hq,_⟩ := History.Word.mk.inj he
      obtain ⟨huv,rfl,hst⟩ := firstAnyZ hz hz' hp hp' hq
      obtain ⟨rfl,rfl⟩ := List.cons.inj huv
      obtain ⟨rfl,rfl⟩ := List.cons.inj hst
      rw [right_det _ j j',b.det b']

def allRaw (S : FoldedTape.Source Q TapeAlphabet) (x y : List (Sym Q)) := ∃ b, WideRaw S b x y

theorem allFunctional (x y z : List (Sym Q)) (h : allRaw S x y) (k : allRaw S x z) : y=z := by
  obtain ⟨_,u,v,a,rfl,rfl⟩ := h
  obtain ⟨_,u',v',b,eq,rfl⟩ := k
  have he := congrArg RawDegree.parse eq
  rw [weak_parse u a.ok.1,weak_parse u' b.ok.1] at he
  subst u'
  exact congrArg RawDegree.encode (a.det b)

theorem allLength {x y : List (Sym Q)} (h : allRaw S x y) : x.length = y.length := by
  obtain ⟨_,u,v,a,rfl,rfl⟩ := h
  rw [weak_word u a.ok.1,weak_word v a.ok.2.1]
  exact a.ok.2.2

variable (S) (a : Machines.Table (Sym Q))
def marker (w : Row Q) : Bool :=
  letI := a.eq
  (List.range w.size).any fun b =>
    (List.range w.size).any fun z => decide (RawDegree.row w = terminal S b z)

theorem mark_ok (w : Row Q) (hw : weak w) : marker S a w = true ↔ anyZ S w := by
  simp only [marker,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨b,_,z,_,he⟩
    exact ⟨b,z,weak_inj hw (wide_weak S .down b z) (he.trans (wide_terminal S b z).symm)⟩
  · rintro ⟨b,z,rfl⟩
    exact ⟨b,by simp [wide];omega,z,by simp [wide];omega,wide_terminal S b z⟩

def terminalCount (l : List (Row Q)) := (l.reverse.takeWhile (marker S a)).length
def countWord (w : List (Sym Q)) := terminalCount S a (RawDegree.parse w).data

theorem end_count (xs ys : List (Row Q))
    (hx : ∀ x ∈ xs, weak x) (h : ∀ x ∈ xs, ¬anyZ S x) (k : ∀ y ∈ ys, anyZ S y) :
    terminalCount S a (xs++ys) = ys.length := by
  have hp : xs.reverse.takeWhile (marker S a)=[] := by
    have hh : ∀ x ∈ xs.reverse, marker S a x ≠ true :=
      fun x hx' hm => h x (List.mem_reverse.mp hx') ((mark_ok S a x (hx x (List.mem_reverse.mp hx'))).mp hm)
    cases g : xs.reverse with
    | nil => rfl
    | cons u us => rw [g] at hh; simp [hh u List.mem_cons_self]
  have hq : ∀ w : List (Row Q), (∀ y ∈ w, anyZ S y) →
      (w++xs.reverse).takeWhile (marker S a)=w := by
    intro w
    induction w with
    | nil => simpa using hp
    | cons y ys ih =>
      intro k
      have hzy := k _ List.mem_cons_self
      have hy := (mark_ok S a _ (anyZ_weak S hzy)).mpr hzy
      simp [hy,ih (fun _ hm => k _ (List.mem_cons_of_mem _ hm))]
  simp [terminalCount,hq ys.reverse (fun _ hy => k _ (List.mem_reverse.mp hy))]

theorem allHalves {x y : List (Sym Q)} (h : allRaw S x y) :
    countWord S a x=2*countWord S a y ∧ 0<countWord S a y ∧ countWord S a x≤x.length := by
  obtain ⟨_,u,v,r,rfl,rfl⟩ := h
  rw [countWord,countWord,weak_parse u r.ok.1,weak_parse v r.ok.2.1]
  have hl : terminalCount S a u.data≤(RawDegree.encode u).length := by
    have h := (weak_lengths u.data r.ok.1.2).2
    have he : terminalCount S a u.data≤u.data.length := by
      unfold terminalCount
      have hle : ∀ w : List (Row Q), (w.takeWhile (marker S a)).length ≤ w.length := by
        intro w
        induction w with
        | nil => rfl
        | cons y ys ih => cases hh : marker S a y <;> simp [hh,ih]
      exact Nat.le_trans (hle _) (Nat.le_of_eq List.length_reverse)
    simp only [RawDegree.encode,Machines.padWord,List.length_append,List.length_replicate]
    omega
  have hU := r.ok.1.2
  have hV := r.ok.2.1.2
  refine ⟨?_,?_,hl⟩ <;> cases r with
  | pack b u z t xs ys ts bs hu hz ht hp j ba =>
    obtain ⟨h1,h2,h3,_⟩ := ba.ok
    have h4 : ∀ r ∈ z::t::ts, anyZ S r := by simp [hz,ht]; exact h1
    have h5 : ∀ r ∈ t::bs, anyZ S r := by simp [ht]; exact h2
    have hu' : ∀ r ∈ u::xs, weak r := fun _ h => hU _ (List.mem_append_left _ h)
    have hv' : ∀ r ∈ ys, weak r := fun _ h => hV _ (List.mem_append_left _ h)
    simp only [end_count S a _ _ hu' hp h4,end_count S a _ _ hv' (preZ j) h5,List.length_cons]
    omega

#print axioms allFunctional
#print axioms allHalves
end FixedSource
