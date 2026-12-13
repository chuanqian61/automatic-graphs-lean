import RawAssembly
namespace RawParsing
open History Machines RawHistory RawScanners RawOverlap RawAssembly
variable {A : Type}

/-- Read the body after its opening delimiter. The third field is the unread suffix. -/
def parseCols : List (RowSymbol A b) →
    Option (List (Fin b → Option A) × List Bool × List (RowSymbol A b))
  | [] => none
  | .stop::xs => some ([],[],xs)
  | .data c t::xs => do
    let (cs,ts,rest) ← parseCols xs
    pure (c::cs,t::ts,rest)
  | _ => none

def parseOne : List (RowSymbol A b) → Option (Row (List A) × List (RowSymbol A b))
  | .start::xs => do
    let (cs,ts,rest) ← parseCols xs
    let p := (cs.flatMap columns).filterMap id
    pure (⟨p,ts.count true - 1,cs.length+2⟩,rest)
  | _ => none

theorem parseCols_codes (w : List (RowSymbol A b)) (cols : List ((Fin b → Option A) × Bool)) :
    parseCols (dataSymbols cols ++ RowSymbol.stop::w) = some (cols.map Prod.fst,cols.map Prod.snd,w) := by
  induction cols with
  | nil => rfl
  | cons col cols ih =>
    obtain ⟨c,t⟩ := col
    simp only [dataSymbols,List.map_cons,List.cons_append,parseCols]
    change (do
      let (cs,ts,rest) ← parseCols (dataSymbols cols ++ RowSymbol.stop::w)
      pure (c::cs,t::ts,rest)) = _
    rw [ih]
    rfl

theorem filter_payload (p : List A) (n : Nat) :
    ((p.map some) ++ List.replicate n none).filterMap id = p := by
  rw [List.filterMap_append]
  have h : (List.replicate n (none : Option A)).filterMap id = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ,ih]
  simp [h,List.filterMap_map,Function.comp_def]

theorem parseOne_encode (r : Row (List A)) (hr : fits List.length b r)
    (w : List (RowSymbol A b)) :
    parseOne (encodeRow b r ++ w) = some (r,w) := by
  let cols := (List.range (r.size-2)).map (fun j =>
    ((fun k : Fin b => r.payload[j*b+k.val]?),decide (j<r.tick+1)))
  have he : encodeRow b r = [.start] ++ dataSymbols cols ++ [.stop] := by
    simp [encodeRow,dataSymbols,cols,List.map_map,Function.comp_def]
  have hsize := hr.1
  rw [he]
  simp only [List.append_assoc,List.singleton_append,parseOne]
  change (do
    let (cs,ts,rest) ← parseCols (dataSymbols cols ++ RowSymbol.stop::w)
    Option.some (((⟨(cs.flatMap columns).filterMap id,ts.count true-1,cs.length+2⟩ : Row (List A))),rest)) = _
  rw [parseCols_codes w cols]
  change some (⟨(cols.map Prod.fst |>.flatMap columns).filterMap id,
    (cols.map Prod.snd |>.count true)-1,(cols.map Prod.fst).length+2⟩,w) = some (r,w)
  have hc : cols.map Prod.fst = payloadColumns b r.payload (r.size-2) := by
    simp [cols,payloadColumns,List.map_map,Function.comp_def]
  have hd : cols.map Prod.snd = List.replicate (r.tick+1) true ++
      List.replicate (r.size-2-(r.tick+1)) false := by
    simpa only [cols,List.map_map,Function.comp_def] using unary_width (r.tick+1) (r.size-2) (by omega)
  have hp : r.payload.length ≤ (r.size-2)*b := by
    simpa [Nat.mul_comm] using hr.2
  rw [hc,flatten_cols b _ _ hp,filter_payload,hd]
  have hm : (payloadColumns b r.payload (r.size-2)).length+2 = r.size := by
    simp [payloadColumns]
    omega
  rw [hm]
  simp [List.count_replicate]

theorem parseOne_shorter {w : List (RowSymbol A b)} {r : Row (List A)}
    {tail : List (RowSymbol A b)} (h : parseOne w = some (r,tail)) :
    tail.length < w.length := by
  have aux : ∀ {w : List (RowSymbol A b)} {cs ts tail},
      parseCols w = some (cs,ts,tail) → tail.length < w.length := by
    intro w
    induction w with
    | nil => simp [parseCols]
    | cons a w ih =>
      intro cs ts tail h
      cases a with
      | start => simp [parseCols] at h
      | blank => simp [parseCols] at h
      | stop =>
        simp [parseCols] at h
        have e := h.2.2
        simp [← e]
      | data c t =>
        cases he : parseCols w with
        | none => simp [parseCols,he] at h
        | some q =>
          obtain ⟨cs',ts',tail'⟩ := q
          simp [parseCols,he] at h
          have hh := ih he
          have e := h.2.2
          simp only [← e,List.length_cons]
          omega
  cases w with
  | nil => simp [parseOne] at h
  | cons a w =>
    cases a with
    | blank => simp [parseOne] at h
    | data => simp [parseOne] at h
    | stop => simp [parseOne] at h
    | start =>
      cases he : parseCols w with
      | none => simp [parseOne,he] at h
      | some q =>
        obtain ⟨cs,ts,t⟩ := q
        simp [parseOne,he] at h
        have hh := aux he
        have e := h.2
        simp only [← e,List.length_cons]
        omega

#print axioms parseOne_encode
#print axioms parseOne_shorter

def parseBody (b : Nat) : Nat → List (RowSymbol A b) → List (Row (List A)) × Nat
  | 0,w => ([],w.length)
  | n+1,w =>
    match parseOne w with
    | none => ([],w.length)
    | some (r,ts) =>
      let (rs,d) := parseBody b n ts
      (r::rs,d)

theorem parseBody_padding (n p : Nat) :
    parseBody b n (List.replicate p (RowSymbol.blank : RowSymbol A b)) = ([],p) := by
  cases n
  · simp [parseBody]
  · cases p <;> simp [List.replicate_succ,parseBody,parseOne]

theorem parseBody_code (xs : List (Row (List A))) (n p : Nat) (hn : xs.length ≤ n)
    (hx : ∀ r ∈ xs, fits List.length b r) :
    parseBody b n (xs.flatMap (encodeRow b) ++ List.replicate p RowSymbol.blank) = (xs,p) := by
  induction xs generalizing n with
  | nil => exact parseBody_padding n p
  | cons x xs ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      have hr := hx x (by simp)
      simp only [List.flatMap_cons,List.append_assoc,parseBody,parseOne_encode _ hr]
      rw [ih n (by simpa using hn) (fun r hm => hx r (by simp [hm]))]

noncomputable local instance : DecidableEq (RowSymbol A b) := fun x y => Classical.propDecidable (x = y)

def rawLeading (a : RowSymbol A b) : Bool :=
  match a with | .blank => true | _ => false

def countLeading : List (RowSymbol A b) → Nat
  | [] => 0
  | c::cs => if rawLeading c then 1+countLeading cs else 0

theorem countLeading_eq (w : List (RowSymbol A b)) :
    countLeading w = leading RowSymbol.blank w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [countLeading,leading,rawLeading,ih]

def parseWord (b : Nat) (w : List (RowSymbol A b)) : Word (List A) :=
  let a := countLeading w
  let (rs,p) := parseBody b w.length (w.drop a)
  ⟨a,rs,p⟩

theorem parseWord_code (u : Word (List A))
    (hn : u.data ≠ []) (hu : ∀ r ∈ u.data, fits List.length b r) :
    parseWord b (EWord (concrete b) u) = u := by
  obtain ⟨a,rs,p⟩ := u
  obtain ⟨r,rs,rfl⟩ := List.exists_cons_of_ne_nil hn
  have hh := lead_EWord (concrete b) a p r rs (hu r (by simp))
  have hm : (r::rs).length ≤ (EWord (concrete b) ⟨a,r::rs,p⟩).length := by
    have aux : ∀ ys : List (Row (List A)),
        (∀ t ∈ ys, fits List.length b t) →
        ys.length ≤ (ys.flatMap (encodeRow b)).length := by
      intro ys
      induction ys with
      | nil => simp
      | cons y ys ih =>
        intro h
        have hp := h y (by simp) |>.1
        have hh := ih (fun t ht => h t (by simp [ht]))
        simp only [List.flatMap_cons,List.length_cons,List.length_append,
          encodeRow_length b y (by omega)]
        omega
    have hp := aux (r::rs) hu
    simp only [EWord,padWord,List.length_append,List.length_replicate] at *
    change (r::rs).length ≤ a + ((r::rs).flatMap (encodeRow b)).length + p
    omega
  have hn : countLeading (EWord (concrete b) ⟨a,r::rs,p⟩) = a := by
    rw [countLeading_eq]
    exact hh
  unfold parseWord
  rw [hn]
  dsimp only
  rw [show (EWord (concrete b) ⟨a,r::rs,p⟩).drop a =
    (r::rs).flatMap (encodeRow b) ++ List.replicate p RowSymbol.blank by
      change (List.replicate a RowSymbol.blank ++ _ ++ _).drop a = _
      rw [List.append_assoc,List.drop_left' (by simp)]
      rfl,parseBody_code _ _ _ hm hu]

def ordinaryColor (b : Nat) (x : List (RowSymbol A b)) := parity (parseWord b x)

theorem color_compiled [DecidableEq A] {s : List A} (d : DFA (Option A × Option A))
    {x y : List (RowSymbol A b)} (he : RawEdge b s d x y) :
    ordinaryColor b x ≠ ordinaryColor b y := by
  have aux {x y : List (RowSymbol A b)} :
      PullbackEdge (concrete b) s (sourceRelation d) x y → ordinaryColor b x ≠ ordinaryColor b y := by
    rintro ⟨p,q,hp,ep,eq,rfl,rfl⟩
    have ex : p.data ≠ [] := by cases hp; simp
    have ey : q.data ≠ [] := by cases hp; simp
    unfold ordinaryColor
    rw [parseWord_code _ ex ep,parseWord_code _ ey eq]
    exact bipartite hp
  rcases (rawEdge_iff s d x y).mp he with h|h
  · exact aux h
  · exact (aux h).symm

#print axioms parseWord_code
#print axioms color_compiled
end RawParsing
