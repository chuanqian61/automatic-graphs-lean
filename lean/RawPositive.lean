import RawParsing
namespace RawPositive
open History Machines RawHistory RawScanners RawOverlap RawAssembly RawParsing
variable {A : Type}

def negate (p : DFA A) : DFA A :=
  ⟨p.S,p.tab,p.init,p.step,fun q => !(p.out q)⟩

theorem negate_ok (p : DFA A) (w : List A) : acc (negate p) w ↔ ¬ acc p w := by
  simp [acc,negate]

def fields (a : RowSymbol A b) : List A :=
  match a with
  | .data c _ => (columns c).filterMap id
  | _ => []

def payloadOf (w : List (RowSymbol A b)) := w.flatMap fields

theorem payloadOf_eq (w : List (RowSymbol A b)) :
    payloadOf w = (payloadOfSymbols w).filterMap id := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have hh := ih
    unfold payloadOf payloadOfSymbols at hh
    cases a <;> simp [payloadOf,payloadOfSymbols,fields,List.filterMap_append,hh]

theorem payloadOf_encoding (r : Row (List A)) (hr : fits List.length b r) :
    payloadOf (encodeRow b r) = r.payload := by
  rw [payloadOf_eq]
  have h : payloadOfSymbols (encodeRow b r) =
      (payloadColumns b r.payload (r.size-2)).flatMap columns := by
    simp [encodeRow,payloadOfSymbols,payloadColumns,List.flatMap_map,Function.comp_def]
  rw [h,flatten_cols,filter_payload]
  simpa [Nat.mul_comm] using hr.2

def lifted (b : Nat) (p : DFA A) : DFA (RowSymbol A b) :=
  ⟨p.S,p.tab,p.init,fun q a => (fields a).foldl p.step q,p.out⟩

theorem lifted_correct (p : DFA A) (w : List (RowSymbol A b)) :
    acc (lifted b p) w ↔ acc p (payloadOf w) := by
  have h (q : p.S) : w.foldl (lifted b p).step q = (payloadOf w).foldl p.step q := by
    induction w generalizing q with
    | nil => rfl
    | cons a w ih =>
      simp only [List.foldl_cons,payloadOf,List.flatMap_cons,List.foldl_append,lifted]
      exact ih _
  unfold acc
  change p.out (w.foldl (lifted b p).step p.init) = true ↔ _
  rw [h]

def rowMatch (b : Nat) (p : DFA A) := conj (rowScanner b false) (lifted b p)

theorem rowMatch_ok (p : DFA A) (w : List (RowSymbol A b)) :
    acc (rowMatch b p) w ↔ ∃ r : Row (List A), fits List.length b r ∧
      w = encodeRow b r ∧ acc p r.payload := by
  simp only [rowMatch,both,ordinaryScanner_encoding,lifted_correct]
  constructor
  · rintro ⟨⟨r,hr,rfl⟩,h⟩
    exact ⟨r,hr,rfl,by rwa [payloadOf_encoding r hr] at h⟩
  · rintro ⟨r,hr,rfl,h⟩
    exact ⟨⟨r,hr,rfl⟩,by rwa [payloadOf_encoding r hr]⟩

def allRows (b : Nat) := rowScanner (A := A) b false

def always (a : Bool) : DFA A :=
  ⟨Unit,⟨[()],by intro x; cases x; simp,inferInstance⟩,(),
    fun _ _ => (),fun _ => a⟩

theorem allRows_as_match (w : List (RowSymbol A b)) :
    acc (allRows b) w ↔ acc (rowMatch b (always true)) w := by
  rw [rowMatch,both,lifted_correct]
  change acc (allRows b) w ↔ acc (allRows b) w ∧ _
  simp [always,acc,allRows]

def encodeRows (b : Nat) (xs : List (Row (List A))) := xs.flatMap (encodeRow b)

theorem encodeRows_append (l r : List (Row (List A))) :
    encodeRows b (l++r) = encodeRows b l ++ encodeRows b r := by simp [encodeRows]

theorem encoded_nonempty (r : Row (List A)) : encodeRow b r ≠ [] := by
  simp [encodeRow]

theorem rows_star (w : List (RowSymbol A b)) :
    acc (star (allRows b)) w ↔ ∃ rs : List (Row (List A)),
      (∀ r ∈ rs, fits List.length b r) ∧ w = encodeRows b rs := by
  rw [star_ok]
  constructor
  · intro h
    induction h with
    | nil => exact ⟨[],by simp,rfl⟩
    | @snoc x y hs hn h ih =>
      obtain ⟨rs,hr,rfl⟩ := ih
      obtain ⟨r,ht,rfl⟩ := (ordinaryScanner_encoding y).mp h
      refine ⟨rs++[r],?_,by rw [encodeRows_append]; simp [encodeRows]⟩
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact hr z hz
      · obtain rfl := List.mem_singleton.mp hz
        exact ht
  · rintro ⟨rs,hr,rfl⟩
    induction rs with
    | nil => exact Star.nil
    | cons r rs ih =>
      have ht := hr r (by simp)
      have hh := (ordinaryScanner_encoding (encodeRow b r)).mpr ⟨r,ht,rfl⟩
      exact star_prepend _ hh (encoded_nonempty r) (ih fun z hz => hr z (by simp [hz]))

#print axioms rowMatch_ok
#print axioms rows_star

theorem encodeRows_inj (xs ys : List (Row (List A)))
    (hx : ∀ r ∈ xs, fits List.length b r) (hy : ∀ r ∈ ys, fits List.length b r)
    (h : encodeRows b xs = encodeRows b ys) : xs=ys := by
  let n := max xs.length ys.length
  have e₁ := parseBody_code xs n 0 (by dsimp [n]; omega) hx
  have e₂ := parseBody_code ys n 0 (by dsimp [n]; omega) hy
  simp only [List.replicate_zero,List.append_nil] at e₁ e₂
  change parseBody b n (encodeRows b xs) = _ at e₁
  change parseBody b n (encodeRows b ys) = _ at e₂
  rw [h,e₂] at e₁
  exact (congrArg Prod.fst e₁).symm

def checkPrefix (p : List (DFA A)) : List (Row (List A)) → Nat :=
  match p with
  | [] => fun _ => 0
  | d::ds => fun
    | [] => 0
    | r::rs => if d.out (r.payload.foldl d.step d.init) then
        1+checkPrefix ds rs else 0

def remainder (b : Nat) (bit : Bool) : DFA (RowSymbol A b) :=
  if bit then star (allRows b) else always false

theorem remainder_ok (w : List (RowSymbol A b)) (bit : Bool) :
    acc (remainder b bit) w ↔ bit = true ∧ acc (star (allRows b)) w := by
  cases bit <;> simp [remainder,always,acc]

/-- On a row body, recognizes first-failure parity. Only used on bodies
    having at least as many rows as there are tests. -/
def scoreBody (b : Nat) : List (DFA A) → Bool → DFA (RowSymbol A b)
  | [],bit => remainder b bit
  | d::ds,bit => either (cat (rowMatch b d) (scoreBody b ds (!bit)))
      (cat (rowMatch b (negate d)) (remainder b bit))

theorem row_split (d : DFA A) (r : Row (List A)) (rs : List (Row (List A)))
    (hr : fits List.length b r) (hs : ∀ x ∈ rs, fits List.length b x)
    (q : DFA (RowSymbol A b))
    (anchor : ∀ w, acc q w → ∃ us : List (Row (List A)),
      (∀ x ∈ us, fits List.length b x) ∧ w = encodeRows b us) :
    acc (cat (rowMatch b d) q) (encodeRows b (r::rs)) ↔
      acc d r.payload ∧ acc q (encodeRows b rs) := by
  rw [cat_ok]
  constructor
  · rintro ⟨x,y,hw,hx,hy⟩
    obtain ⟨u,hu,rfl,hdu⟩ := (rowMatch_ok d x).mp hx
    obtain ⟨us,hus,rfl⟩ := anchor y hy
    have hw : encodeRows b (r::rs) = encodeRows b (u::us) := hw
    have yes := encodeRows_inj (r::rs) (u::us)
      (fun x hx => (List.mem_cons.mp hx).elim (fun h => h.symm ▸ hr) (hs x))
      (fun x hx => (List.mem_cons.mp hx).elim (fun h => h.symm ▸ hu) (hus x)) hw
    obtain ⟨rfl,rfl⟩ := List.cons.inj yes
    exact ⟨hdu,hy⟩
  · rintro ⟨hd,hq⟩
    exact ⟨_,_,rfl,(rowMatch_ok d _).mpr ⟨r,hr,rfl,hd⟩,hq⟩

theorem scoreBody_legal (ds : List (DFA A)) (bit : Bool) (w : List (RowSymbol A b))
    (h : acc (scoreBody b ds bit) w) :
    ∃ us : List (Row (List A)), (∀ x ∈ us, fits List.length b x) ∧ w = encodeRows b us := by
  induction ds generalizing bit w with
  | nil => exact (rows_star w).mp ((remainder_ok w bit).mp h).2
  | cons d ds ih =>
    simp only [scoreBody,either_ok,cat_ok] at h
    have combine (r : Row (List A)) (rs : List (Row (List A))) (hr : fits List.length b r)
        (hrs : ∀ x ∈ rs, fits List.length b x)
        (hw : w = encodeRow b r ++ encodeRows b rs) :
        ∃ us : List (Row (List A)), (∀ x ∈ us, fits List.length b x) ∧ w=encodeRows b us :=
      ⟨r::rs,fun x hx => (List.mem_cons.mp hx).elim (fun h => h.symm ▸ hr) (hrs x),hw⟩
    rcases h with ⟨x,y,hw,hx,hy⟩|⟨x,y,hw,hx,hy⟩
    · obtain ⟨r,hr,rfl,_⟩ := (rowMatch_ok d x).mp hx
      obtain ⟨rs,hrs,rfl⟩ := ih _ _ hy
      exact combine r rs hr hrs hw
    · obtain ⟨r,hr,rfl,_⟩ := (rowMatch_ok (negate d) x).mp hx
      obtain ⟨rs,hrs,rfl⟩ := (rows_star y).mp ((remainder_ok y bit).mp hy).2
      exact combine r rs hr hrs hw

theorem scoreBody_ok (ds : List (DFA A)) (rs : List (Row (List A))) (bit : Bool)
    (hr : ∀ x ∈ rs, fits List.length b x) (hl : ds.length ≤ rs.length) :
    acc (scoreBody b ds bit) (encodeRows b rs) ↔
      (checkPrefix ds rs % 2 = 1 ↔ bit = false) := by
  induction ds generalizing rs bit with
  | nil =>
    simp only [scoreBody,remainder_ok,checkPrefix]
    have hh := (rows_star (encodeRows b rs)).mpr ⟨rs,hr,rfl⟩
    cases bit <;> simp_all
  | cons d ds ih =>
    cases rs with
    | nil => simp at hl
    | cons r rs =>
      have he := hr r (by simp)
      have hs : ∀ x ∈ rs, fits List.length b x := fun x hx => hr x (by simp [hx])
      simp only [scoreBody,either_ok,
        row_split d r rs he hs _ (fun w h => scoreBody_legal _ _ _ h),
        row_split (negate d) r rs he hs _ (fun w h => (rows_star w).mp ((remainder_ok w bit).mp h).2),
        negate_ok,remainder_ok,checkPrefix]
      have hh := (rows_star (encodeRows b rs)).mpr ⟨rs,hs,rfl⟩
      have hsub : ds.length ≤ rs.length := by simpa using hl
      rw [ih rs (!bit) hs hsub]
      by_cases h : acc d r.payload
      · change d.out (r.payload.foldl d.step d.init) = true at h
        simp [acc,h,hh]
        cases bit <;> simp <;> omega
      · change ¬ d.out (r.payload.foldl d.step d.init) = true at h
        simp only [acc] at hh
        simp [acc,h,hh]

#print axioms scoreBody_ok

def tests (f : Nat → DFA A) : Nat → List (DFA A)
  | 0 => [f 0]
  | t+1 => f (t+1)::tests f t

theorem tests_length (f : Nat → DFA A) (t : Nat) :
    (tests f t).length = t+1 := by induction t <;> simp_all [tests]

theorem checkPrefix_score (f : Nat → DFA A) {R : List A → List A → Prop}
    (hc : ∀ i w, acc (f i) w ↔ TerminalAt R w i)
    (t : Nat) (rs : List (Row (List A))) :
    checkPrefix (tests f t) rs = score R t rs := by
  induction t generalizing rs with
  | zero =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      have h := hc 0 r.payload
      by_cases hp : acc (f 0) r.payload
      · have ht := h.mp hp
        change (f 0).out (r.payload.foldl (f 0).step (f 0).init) = true at hp
        simp [tests,checkPrefix,score,ht,hp]
      · have ht := mt h.mpr hp
        change ¬ (f 0).out (r.payload.foldl (f 0).step (f 0).init) = true at hp
        simp [tests,checkPrefix,score,ht,hp]
  | succ t ih =>
    cases rs with
    | nil => rfl
    | cons r rs =>
      have h := hc (t+1) r.payload
      by_cases hp : acc (f (t+1)) r.payload
      · have ht := h.mp hp
        change (f (t+1)).out (r.payload.foldl (f (t+1)).step (f (t+1)).init) = true at hp
        simp [tests,checkPrefix,score,ht,hp,ih]
      · have ht := mt h.mpr hp
        change ¬ (f (t+1)).out (r.payload.foldl (f (t+1)).step (f (t+1)).init) = true at hp
        simp [tests,checkPrefix,score,ht,hp]

def longScore (b : Nat) (f : Nat → DFA A) (t : Nat) := scoreBody b (tests f t) false

theorem longScore_on_encoding (f : Nat → DFA A) {R : List A → List A → Prop}
    (hc : ∀ i w, acc (f i) w ↔ TerminalAt R w i)
    (t : Nat) (rs : List (Row (List A))) (hr : ∀ r ∈ rs, fits List.length b r)
    (hl : t+1 ≤ rs.length) :
    acc (longScore b f t) (encodeRows b rs) ↔ score R t rs % 2 = 1 := by
  rw [longScore,scoreBody_ok _ _ _ hr (by rwa [tests_length]),checkPrefix_score f hc]
  simp

#print axioms longScore_on_encoding

def atLeast (b : Nat) : Nat → DFA (RowSymbol A b)
  | 0 => star (allRows b)
  | n+1 => cat (allRows b) (atLeast b n)

theorem atLeast_ok (n : Nat) (w : List (RowSymbol A b)) :
    acc (atLeast b n) w ↔ ∃ rs : List (Row (List A)),
      (∀ r ∈ rs, fits List.length b r) ∧ n ≤ rs.length ∧ w=encodeRows b rs := by
  induction n generalizing w with
  | zero =>
    simpa only [atLeast,Nat.zero_le,true_and] using rows_star w
  | succ n ih =>
    simp only [atLeast,cat_ok,allRows,ordinaryScanner_encoding,ih]
    constructor
    · rintro ⟨x,y,hw,⟨r,hr,rfl⟩,⟨rs,hs,hn,rfl⟩⟩
      exact ⟨r::rs,fun z hz => (List.mem_cons.mp hz).elim (fun e => e.symm ▸ hr) (hs _),
        by simp [hn],hw⟩
    · rintro ⟨rs,hs,hn,rfl⟩
      cases rs with
      | nil => simp at hn
      | cons r rs =>
        exact ⟨_,_,rfl,⟨r,hs r (by simp),rfl⟩,
          ⟨rs,fun u hu => hs u (by simp [hu]),by simpa using hn,rfl⟩⟩

theorem atLeast_count (n : Nat) (rs : List (Row (List A)))
    (hs : ∀ r ∈ rs, fits List.length b r) :
    acc (atLeast b n) (encodeRows b rs) ↔ n ≤ rs.length := by
  rw [atLeast_ok]
  constructor
  · rintro ⟨r',h',hn,he⟩
    obtain rfl := encodeRows_inj rs r' hs h' he
    exact hn
  · exact fun hn => ⟨rs,hs,hn,rfl⟩

def blanks (b : Nat) : DFA (RowSymbol A b) := preMap (sameBlanks b) (fun x => (x,x))

theorem blanks_ok (w : List (RowSymbol A b)) :
    acc (blanks b) w ↔ ∃ n, w = List.replicate n RowSymbol.blank := by
  rw [blanks,preMap_ok,blanksExact]
  constructor
  · rintro ⟨n,hn⟩
    have hl := congrArg (List.map Prod.fst) hn
    exact ⟨n,by simpa [List.map_map,Function.comp_def] using hl⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n,by simp⟩

def padded (b : Nat) (d : DFA (RowSymbol A b)) : DFA (RowSymbol A b) :=
  cat (blanks b) (cat d (blanks b))

theorem padding_transfer (d : DFA (RowSymbol A b))
    (u : Word (List A))
    (hn : u.data ≠ []) (hu : ∀ r ∈ u.data, fits List.length b r)
    (hh : ∀ w, acc d w → ∃ rs : List (Row (List A)), rs ≠ [] ∧
        (∀ r ∈ rs, fits List.length b r) ∧ w = encodeRows b rs) :
    acc (padded b d) (EWord (concrete b) u) ↔ acc d (encodeRows b u.data) := by
  simp only [padded,cat_ok,blanks_ok]
  constructor
  · rintro ⟨x,y,he,⟨pre,rfl⟩,q,z,rfl,hq,⟨post,rfl⟩⟩
    obtain ⟨rs,hr,hs,rfl⟩ := hh q hq
    let v : Word (List A) := ⟨pre,rs,post⟩
    have he' : EWord (concrete b) u = EWord (concrete b) v := by
      change EWord (concrete b) u =
        (List.replicate pre RowSymbol.blank ++ encodeRows b rs) ++ List.replicate post RowSymbol.blank
      simpa only [List.append_assoc] using he
    have ev := congrArg (parseWord b) he'
    rw [parseWord_code _ hn hu,parseWord_code _ hr hs] at ev
    subst u
    exact hq
  · intro hu
    refine ⟨List.replicate u.pre RowSymbol.blank,
      encodeRows b u.data ++ List.replicate u.post RowSymbol.blank,?_,
      ⟨u.pre,rfl⟩,encodeRows b u.data,List.replicate u.post RowSymbol.blank,rfl,hu,⟨u.post,rfl⟩⟩
    change (List.replicate u.pre RowSymbol.blank ++ encodeRows b u.data) ++
      List.replicate u.post RowSymbol.blank = _
    exact List.append_assoc ..

def longDomain (b t : Nat) : DFA (RowSymbol A b) := padded b (atLeast b (t+2))

theorem longDomain_on_encoding (u : Word (List A)) (t : Nat) (hn : u.data ≠ [])
    (hu : ∀ r ∈ u.data, fits List.length b r) :
    acc (longDomain b t) (EWord (concrete b) u) ↔ t+1 < u.data.length := by
  rw [longDomain,padding_transfer _ _ hn hu,atLeast_count _ _ hu]
  · omega
  · intro w hw
    obtain ⟨rs,hs,hl,he⟩ := (atLeast_ok (t+2) w).mp hw
    exact ⟨rs,by intro hr; simp [hr] at hl,hs,he⟩

def longClassifier (b t : Nat) (f : Nat → DFA A) : DFA (RowSymbol A b) :=
  padded b (conj (atLeast b (t+2)) (longScore b f t))

theorem longClassifier_on_encoding (u : Word (List A)) (t : Nat) (f : Nat → DFA A)
    {R : List A → List A → Prop} (hc : ∀ i w, acc (f i) w ↔ TerminalAt R w i)
    (hn : u.data ≠ []) (hu : ∀ r ∈ u.data, fits List.length b r) :
    acc (longClassifier b t f) (EWord (concrete b) u) ↔
      t+1 < u.data.length ∧ score R t u.data % 2 = 1 := by
  unfold longClassifier
  rw [padding_transfer _ _ hn hu,both,atLeast_count _ _ hu]
  · constructor
    · rintro ⟨hl,hs⟩
      exact ⟨by omega,(longScore_on_encoding f hc t _ hu (by omega)).mp hs⟩
    · rintro ⟨hl,hs⟩
      exact ⟨by omega,(longScore_on_encoding f hc t _ hu (by omega)).mpr hs⟩
  · intro w hw
    obtain ⟨hl,_⟩ := (both _ _ _).mp hw
    obtain ⟨rs,hs,hn,he⟩ := (atLeast_ok _ w).mp hl
    exact ⟨rs,by intro hr; simp [hr] at hn,hs,he⟩

#print axioms longClassifier_on_encoding
end RawPositive
