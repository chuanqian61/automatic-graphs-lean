import RevTests

/-! Fixed-start C2-33 merger: recognition of the first genuine terminal
slot and synchronous pair-to-single suffix merges, not arbitrary joins. -/
namespace RawMerge
open RawGrammar RevTape RawAssembly RawDegree Machines LinearDegree RawScanners RevTests
variable {Q G A : Type}

def diagonal (a : Table A) (z : DFA A) : DFA (A × A) := by
  letI := a.eq
  exact conj (preMap z Prod.fst) (TapePatterns.allBy (fun p => decide (p.1=p.2)))

theorem diag_ok (a : Table A) (z : DFA A) (x y : List A) :
    runs (diagonal a z) x y ↔ acc z x ∧ x=y := by
  letI := a.eq
  have eq (w : List (A × A)) :
      (∀ p ∈ w, decide (p.1=p.2) = true) ↔ w.map Prod.fst = w.map Prod.snd := by
    simp only [decide_eq_true_eq,List.map_inj_left]
  constructor
  · rintro ⟨w,h,rfl,rfl⟩
    simpa only [diagonal,both,preMap_ok,TapePatterns.allBy_correct,eq] using h
  · rintro ⟨h,rfl⟩
    obtain ⟨hl,hr⟩ := zip_maps x x rfl
    exact ⟨x.zip x,by simp only [diagonal,both,preMap_ok,TapePatterns.allBy_correct,eq,hl,hr,h,and_self],hl,hr⟩

def double (z : DFA A) := conj (preMap (cat z z) (Prod.fst : A × A → A)) (preMap z Prod.snd)

theorem double_ok (z : DFA A) (x y : List A) :
    runs (double z) x y ↔ (∃ u v, x=u++v ∧ acc z u ∧ acc z v) ∧ acc z y ∧ x.length=y.length := by
  constructor
  · rintro ⟨w,h,rfl,rfl⟩
    simp only [double,both,preMap_ok,cat_ok] at h
    exact ⟨h.1,h.2,by simp⟩
  · rintro ⟨h,hy,hxy⟩
    obtain ⟨hl,hr⟩ := zip_maps x y hxy
    exact ⟨x.zip y,by simp only [double,both,preMap_ok,cat_ok,hl,hr,h,hy,and_self],hl,hr⟩

theorem finals_ok (a : Table (Symbol Q G)) {f : M Q G} {s : Tape.Config Q G}
    (hf : Final s f) (x : Text Q G) : acc (finals a f) x ↔ ∃ r, Z s r ∧ x=row r := by
  rw [finals,project]
  constructor
  · rintro ⟨v,hv,_,h⟩
    obtain ⟨u,hu,_,he⟩ := (hf v _).mp ((runs_zip f _ _).mpr ⟨hv,h⟩)
    exact ⟨u,hu,he⟩
  · rintro ⟨r,hr,rfl⟩
    obtain ⟨he,h⟩ := (runs_zip f _ _).mp ((hf _ _).mpr ⟨r,hr,rfl,rfl⟩)
    exact ⟨_,he,rfl,h⟩

theorem doubled (a : Table (Symbol Q G)) {f : M Q G} {s : Tape.Config Q G}
    (hf : Final s f) (x y : Text Q G) :
    runs (double (finals a f)) x y ↔ ∃ u v w,
      Z s u ∧ Z s v ∧ Z s w ∧ w.size=u.size+v.size ∧ x=row u++row v ∧ y=row w := by
  simp only [double_ok,finals_ok a hf]
  constructor
  · rintro ⟨⟨_,_,rfl,⟨u,hu,rfl⟩,v,hv,rfl⟩,⟨w,hw,rfl⟩,he⟩
    rw [List.length_append,size_row _ (liveZ _ _ hu),size_row _ (liveZ _ _ hv),size_row _ (liveZ _ _ hw)] at he
    exact ⟨_,_,_,hu,hv,hw,he.symm,rfl,rfl⟩
  · rintro ⟨u,v,w,hu,hv,hw,he,rfl,rfl⟩
    exact ⟨⟨_,_,rfl,⟨_,hu,rfl⟩,_,hv,rfl⟩,⟨_,hw,rfl⟩,by
      rw [List.length_append,size_row _ (liveZ _ _ hu),size_row _ (liveZ _ _ hv),size_row _ (liveZ _ _ hw),he]⟩

theorem mergedSnoc {s : Tape.Config Q G} {xs ys : List (R Q G)} (h : Merges s xs ys)
    {u v w : R Q G} (hu : Z s u) (hv : Z s v) (hw : Z s w) (he : w.size=u.size+v.size) :
    Merges s (xs++[u,v]) (ys++[w]) := by
  induction h with
  | nil => exact .cons hu hv hw he .nil
  | cons a b c e _ ih => exact .cons a b c e ih

theorem merges_ok (a : Table (Symbol Q G)) {f : M Q G} {s : Tape.Config Q G}
    (hf : Final s f) (x y : Text Q G) :
    runs (star (double (finals a f))) x y ↔ ∃ xs ys, Merges s xs ys ∧
      x=xs.flatMap row ∧ y=ys.flatMap row := by
  constructor
  · rintro ⟨l,h,rfl,rfl⟩
    rw [star_ok] at h
    induction h with
    | nil => exact ⟨[],[],.nil,rfl,rfl⟩
    | @snoc _ _ _ _ hb ih =>
      obtain ⟨xs,ys,hh,hx,hy⟩ := ih
      obtain ⟨u,v,w,hu,hv,hw,he,tx,ty⟩ := (doubled a hf _ _).mp ⟨_,hb,rfl,rfl⟩
      exact ⟨_,_,mergedSnoc hh hu hv hw he,by simp [hx,tx],by simp [hy,ty]⟩
  · rintro ⟨_,_,h,rfl,rfl⟩
    induction h with
    | nil => exact ⟨[],(star_ok _ _).mpr .nil,rfl,rfl⟩
    | @cons u v w xs ys hu hv hw he _ ih =>
      obtain ⟨p,hp,px,py⟩ := ih
      obtain ⟨q,hq,qx,qy⟩ := (doubled a hf _ _).mpr ⟨u,v,w,hu,hv,hw,he,rfl,rfl⟩
      have hn : q≠[] := by intro e; simp [e,RawDegree.row] at qx
      exact ⟨_,(star_ok _ _).mpr (star_prepend _ hq hn ((star_ok _ _).mp hp)),
        by simp [px,qx], by simp [py,qy]⟩

def whenTop (j : M Q G) (z : RevTests.A Q G) := conj j (preMap z Prod.fst)
theorem top_ok (j : M Q G) (z : RevTests.A Q G) (x y : Text Q G) :
    runs (whenTop j z) x y ↔ runs j x y ∧ acc z x := by
  constructor
  · rintro ⟨w,h,rfl,rfl⟩
    rw [whenTop,both,preMap_ok] at h
    exact ⟨⟨w,h.1,rfl,rfl⟩,h.2⟩
  · rintro ⟨⟨w,h,rfl,rfl⟩,hx⟩
    exact ⟨w,(both ..).mpr ⟨h,(preMap_ok ..).mpr hx⟩,rfl,rfl⟩

theorem goodJ {m : Tape.Machine Q G} {x y : R Q G} (h : J m y x) : good x := by
  obtain ⟨n,h₁,h₂,_,hu,_,hf,_⟩ := h
  exact ⟨n,h₂.trans h₁,hf,hu⟩

theorem chunks_ok (p : RevTests.A Q G) (T : R Q G → Prop) {s : Tape.Config Q G}
    (hp : ∀ u, good u → (acc p (row u) ↔ T u))
    {j : M Q G} {m : Tape.Machine Q G} (hj : Middle m j) (x y : Text Q G) :
    runs (star (whenTop j (RawPositive.negate p))) x y ↔
    ∃ xs ys, Joint (original m s) xs ys ∧ (∀ u ∈ xs, ¬T u) ∧
      x=xs.flatMap row ∧ y=ys.flatMap row := by
  constructor
  · rintro ⟨l,h,rfl,rfl⟩
    rw [star_ok] at h
    induction h with
    | nil => exact ⟨[],[],.nil,by simp,rfl,rfl⟩
    | @snoc _ _ _ _ hb ih =>
      obtain ⟨xs,ys,hh,ho,hx,hy⟩ := ih
      obtain ⟨h1,h2⟩ := (top_ok ..).mp ⟨_,hb,rfl,rfl⟩
      obtain ⟨u,v,hj',tx,ty⟩ := (hj _ _).mp h1
      rw [tx,RawPositive.negate_ok,hp u (goodJ hj')] at h2
      exact ⟨_,_,jointSnoc hh (u:=u) (v:=v) hj',by
        intro r hr
        rcases List.mem_append.mp hr with hr|hr
        · exact ho r hr
        · obtain rfl := List.mem_singleton.mp hr
          exact h2,by simp [hx,tx],by simp [hy,ty]⟩
  · rintro ⟨_,_,h,ho,rfl,rfl⟩
    induction h with
    | nil => exact ⟨[],(star_ok _ _).mpr .nil,rfl,rfl⟩
    | @cons u v xs ys hh _ ih =>
      obtain ⟨r,hp₁,px,py⟩ := ih (fun r hr => ho r (List.mem_cons_of_mem _ hr))
      have he : acc (RawPositive.negate p) (row u) :=
        (RawPositive.negate_ok ..).mpr (fun h => ho _ List.mem_cons_self ((hp u (goodJ hh)).mp h))
      obtain ⟨q,hq,qx,qy⟩ := (top_ok ..).mpr ⟨(hj _ _).mpr ⟨u,v,hh,rfl,rfl⟩,he⟩
      have hn : q≠[] := by intro e; simp [e,RawDegree.row] at qx
      exact ⟨_,(star_ok _ _).mpr (star_prepend _ hq hn ((star_ok _ _).mp hp₁)),
        by simp [px,qx],by simp [py,qy]⟩

theorem last_ok (p : RevTests.A Q G) (T : R Q G → Prop)
    (hp : ∀ u, good u → (acc p (row u) ↔ T u))
    {j : M Q G} {m : Tape.Machine Q G} (hj : Middle m j) (x y : Text Q G) :
    runs (whenTop j p) x y ↔ ∃ u v, J m v u ∧ T u ∧ x=row u ∧ y=row v := by
  rw [top_ok,hj]
  constructor
  · rintro ⟨⟨u,v,h,rfl,rfl⟩,he⟩
    exact ⟨u,v,h,(hp _ (goodJ h)).mp he,rfl,rfl⟩
  · rintro ⟨u,v,h,hu,rfl,rfl⟩
    exact ⟨⟨u,v,h,rfl,rfl⟩,(hp _ (goodJ h)).mpr hu⟩

theorem unSnoc {m : Tape.Machine Q G} {s : Tape.Config Q G} {xs ys : List (R Q G)} {z : R Q G}
    (h : Joint (original m s) (xs++[z]) ys) :
    ∃ vs v, ys=vs++[v] ∧ Joint (original m s) xs vs ∧ J m v z := by
  induction xs generalizing ys with
  | nil =>
    cases h with
    | cons hj h =>
      cases h
      exact ⟨[],_,rfl,.nil,hj⟩
  | cons a xs ih =>
    cases h with
    | cons hj h =>
      obtain ⟨vs,v,rfl,h₁,h₂⟩ := ih h
      exact ⟨_::vs,v,rfl,.cons hj h₁,h₂⟩

def rest (a : Table (Symbol Q G)) (j : M Q G) (p : RevTests.A Q G) (b : M Q G) :=
  cat (star (whenTop j (RawPositive.negate p))) (cat (whenTop j p) (cat (diagonal a p) (star b)))

def direct (a : Table (Symbol Q G)) (i j f : M Q G) :=
  cat pads (cat i (rest a j (finals a f) (double (finals a f))))

def graph (a : Table (Symbol Q G)) (i j f : M Q G) :=
  either (direct a i j f) (preMap (direct a i j f) Prod.swap)

theorem direct_ok (a : Table (Symbol Q G)) {m : Tape.Machine Q G} {s : Tape.Config Q G}
    {i j f : M Q G} (hi : Init s i) (hj : Middle m j) (hf : Final s f) (x y : Text Q G) :
    runs (direct a i j f) x y ↔ mergerRaw m s x y := by
  unfold Init at hi
  have he := finals_row a hf
  simp only [direct,rest,runs_cat,runs_pads,hi,chunks_ok _ _ (s:=s) he hj,
    last_ok _ _ he hj,diag_ok,finals_ok a hf,merges_ok a hf]
  constructor
  · rintro ⟨_,_,_,_,⟨k,rfl,rfl⟩,⟨_,_,_,_,⟨u,hu,rfl,rfl⟩,⟨_,_,_,_,⟨xs,vs,h,ho,rfl,rfl⟩,
      ⟨_,_,_,_,⟨z,v,hv,hz,rfl,rfl⟩,⟨_,_,_,_,⟨⟨t,ht,rfl⟩,hy⟩,⟨ts,bs,hb,rfl,rfl⟩,rfl,rfl⟩,
      rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
    subst_vars
    have hn : ∀ r ∈ u::xs, ¬ Z s r := by
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · obtain ⟨n,_,rfl⟩ := hu
        rintro ⟨p,_,h⟩
        cases h
      · exact ho _ hr
    refine ⟨_,_,.pack k u z t xs (vs++[v]) ts bs hu hz ht hn (jointSnoc h hv) hb,?_,?_⟩ <;>
      simp only [encode,padWord,add_rep,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc,List.replicate_zero]
  · rintro ⟨u,v,h,rfl,rfl⟩
    cases h with
    | pack k u z t xs ys ts bs hu hz ht ho h hb =>
      obtain ⟨vs,v,rfl,h',hv⟩ := unSnoc h
      refine ⟨_,_,_,_,⟨k,rfl,rfl⟩,⟨_,_,_,_,⟨u,hu,rfl,rfl⟩,⟨_,_,_,_,⟨xs,vs,h',
        fun r hr => ho _ (List.mem_cons_of_mem _ hr),rfl,rfl⟩,
        ⟨_,_,_,_,⟨z,v,hv,hz,rfl,rfl⟩,⟨_,_,_,_,⟨⟨t,ht,rfl⟩,rfl⟩,⟨ts,bs,hb,rfl,rfl⟩,rfl,rfl⟩,
        rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,?_,?_⟩ <;>
        simp only [encode,padWord,add_rep,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc,List.replicate_zero]

theorem graph_ok (a : Table (Symbol Q G)) {m : Tape.Machine Q G} {s : Tape.Config Q G}
    {i j f : M Q G} (hi : Init s i) (hj : Middle m j) (hf : Final s f) (x y : Text Q G) :
    (x.length=y.length ∧ acc (graph a i j f) (x.zip y)) ↔
    mergerRaw m s x y ∨ mergerRaw m s y x := by
  simp only [graph,either_ok,preMap_ok,map_zip_swap,←direct_ok a hi hj hf,runs_zip]
  constructor
  · rintro ⟨h,hx|hy⟩
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr ⟨h.symm,hy⟩
  · rintro (⟨h,hx⟩|⟨h,hy⟩)
    · exact ⟨h,Or.inl hx⟩
    · exact ⟨h.symm,Or.inr hy⟩

#print axioms graph_ok
end RawMerge
