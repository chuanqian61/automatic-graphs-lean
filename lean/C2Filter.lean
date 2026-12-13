import C2Fixed
namespace C2Filter
open Machines RawHistory RawAssembly RawScanners RawParsing RawPositive RawOverlap History

variable {A : Type} {b : Nat}
abbrev Letter (A : Type) := RowSymbol A 2
abbrev Pair (A : Type) := Letter A × Letter A

def wildRow (b : Nat) : DFA (RowSymbol A b) :=
  ⟨InitShape × Option Bool,prod initShapeTable padStateTable,(.start,some false),
    fun (s,p) a => (initShapeStep s a,
      match a with
      | .data c _ => (columns c).foldl payloadStep p
      | _ => p),
    fun (s,p) => decide (s = .done) && p.isSome⟩

theorem wildStages (w : List (RowSymbol A b)) (s : InitShape) (p : Option Bool) :
    w.foldl (wildRow b).step (s,p) =
      (w.foldl initShapeStep s, (payloadOfSymbols w).foldl payloadStep p) := by
  induction w generalizing s p with
  | nil => rfl
  | cons a w ih =>
    cases a with
    | blank => exact ih (initShapeStep s .blank) p
    | start => exact ih (initShapeStep s .start) p
    | stop => exact ih (initShapeStep s .stop) p
    | data c t =>
      simpa only [payloadOfSymbols,List.foldl_cons,List.flatMap_cons,List.foldl_append] using
        ih (initShapeStep s (.data c t)) ((columns c).foldl payloadStep p)

theorem wildRow_ok [DecidableEq A] (w : List (RowSymbol A b)) :
    acc (wildRow b) w ↔ ∃ s, acc (initialScanner b s) w := by
  unfold acc
  rw [show (wildRow b (A:=A)).init = (InitShape.start,some false) from rfl,wildStages]
  change (decide (_ = InitShape.done) && Option.isSome _) = true ↔ ∃ s, acc (initialScanner b s) w
  rw [Bool.and_eq_true,decide_eq_true_eq,initShape_exact,Option.isSome_iff_ne_none]
  have hep (c : Fin b → Option A) (cs : List (Fin b → Option A)) :
      payloadOfSymbols ([.start,.data c true] ++ zeroData cs ++ [.stop]) =
        (c::cs).flatMap columns := by
    simp [payloadOfSymbols,zeroData,List.flatMap_map,Function.comp_def]
  constructor
  · rintro ⟨⟨c,cs,rfl⟩,h⟩
    rw [hep] at h
    obtain ⟨s,n,he⟩ := payload_sound _ h
    exact ⟨s,(initialScanner_exact _ _).mpr ⟨c,cs,n,rfl,he⟩⟩
  · rintro ⟨s,hs⟩
    obtain ⟨c,cs,n,rfl,he⟩ := (initialScanner_exact _ _).mp hs
    refine ⟨⟨c,cs,rfl⟩,?_⟩
    rw [hep,he,payload_complete]; simp

def wildPair (b : Nat) : DFA (RowSymbol A b × RowSymbol A b) :=
  preMap (blankUpper b (wildRow b)) Prod.swap

theorem wildPair_ok [DecidableEq A] (w : List (RowSymbol A b × RowSymbol A b)) :
    acc (wildPair b) w ↔ ∃ s, acc (initPairScanner b s) w := by
  simp only [wildPair,initPairScanner,preMap_ok,blankUpper_ok,wildRow_ok]
  exact ⟨fun ⟨h,s,hs⟩ => ⟨s,h,hs⟩, fun ⟨s,h,hs⟩ => ⟨h,s,hs⟩⟩

def wild (d : DFA (PadPair A)) : DFA (Pair A) :=
  cat (sameBlanks 2) (cat (wildPair 2)
    (cat (star (overlapScanner 2 d)) (cat (fullPairScanner 2) (sameBlanks 2))))

theorem wild_ok [DecidableEq A] (d : DFA (PadPair A)) (w : List (Pair A)) :
    acc (wild d) w ↔ ∃ s, acc (directedCompiler 2 s d) w := by
  simp only [wild,directedCompiler,cat_ok,wildPair_ok]
  constructor
  · rintro ⟨x,y,he,hx,l,r,hr,⟨s,hs⟩,h⟩
    exact ⟨s,x,y,he,hx,l,r,hr,hs,h⟩
  · rintro ⟨s,x,y,he,hx,l,r,hr,hs,h⟩
    exact ⟨x,y,he,hx,l,r,hr,⟨s,hs⟩,h⟩

def isStop : RowSymbol A b → Bool
  | .stop => true
  | _ => false

def fstPayload : List (RowSymbol A b) → List A
  | [] => []
  | x::xs => if isStop x then [] else fields x ++ fstPayload xs

theorem fstPayload_row (r : Row (List A)) (h : fits List.length b r) (rest : List (RowSymbol A b)) :
    fstPayload (encodeRow b r ++ rest) = r.payload := by
  have hf (xs : List (RowSymbol A b)) (hx : ∀ x ∈ xs, isStop x = false) :
      fstPayload (xs++(.stop::rest)) = payloadOf xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.cons_append,fstPayload,if_neg (by rw [hx x List.mem_cons_self]; decide)]
      rw [ih (fun a ha => hx a (List.mem_cons_of_mem _ ha))]
      rfl
  have hh := payloadOf_encoding r h
  unfold encodeRow at *
  rw [List.append_assoc,show [(.stop : RowSymbol A b)] ++ rest = .stop::rest by rfl,hf]
  · simpa [payloadOf,fields] using hh
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · rfl
    · obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
      rfl

theorem fieldExtract [DecidableEq A] (s : List A) (d : DFA (PadPair A)) (w : List (Pair A))
    (h : acc (directedCompiler 2 s d) w) : fstPayload (w.map Prod.fst) = s := by
  rw [directedCompiler,cat_ok] at h
  obtain ⟨x,y,rfl,hx,hy⟩ := h
  obtain ⟨n,rfl⟩ := (blanksExact _).mp hx
  obtain ⟨l,r,rfl,hl,_⟩ := (cat_ok ..).mp hy
  rw [initPairScanner,preMap_ok,blankUpper_ok] at hl
  have hs : (l.map Prod.swap).map Prod.snd = l.map Prod.fst := by simp [List.map_map,Function.comp_def]
  rw [hs,initialScanner_encoding] at hl
  obtain ⟨_,u,hu,he,_,he'⟩ := hl
  rw [List.map_append,List.map_append,he']
  have hp (k : Nat) (a : List (Letter A)) :
      fstPayload ((List.replicate k ((.blank,.blank) : Pair A)).map Prod.fst ++ a) = fstPayload a := by
    induction k with
    | zero => rfl
    | succ k ih => exact ih
  rw [hp,fstPayload_row u hu,he]

def cursorStep (step : Q → A → Q) (z : Bool × Q) (a : RowSymbol A b) : Bool × Q :=
   if z.1 then z else (isStop a,(fields a).foldl step z.2)

def cursor (d : DFA A) : DFA (Letter A) :=
  ⟨Bool × d.S,prod Machines.boolTable d.tab,(false,d.init),cursorStep d.step,fun z => d.out z.2⟩

theorem cursor_ok (d : DFA A) (xs : List (Letter A)) :
    acc (cursor d) xs ↔ acc d (fstPayload xs) := by
  have hd (l : List (Letter A)) (q : d.S) :
      l.foldl (cursorStep d.step) (true,q) = (true,q) := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have hs (q : d.S) :
      (xs.foldl (cursorStep d.step) (false,q)).2 = (fstPayload xs).foldl d.step q := by
    induction xs generalizing q with
    | nil => rfl
    | cons x xs ih =>
      rw [List.foldl_cons,fstPayload]
      cases x with
      | stop => exact congrArg Prod.snd (hd xs q)
      | start => exact ih _
      | blank => exact ih _
      | data c b =>
        simp only [cursorStep,isStop,Bool.false_eq_true,if_false,List.foldl_append]
        exact ih _
  change d.out (xs.foldl (cursorStep d.step) (false,d.init)).2 = true ↔ acc d (fstPayload xs)
  unfold acc
  rw [hs]

def filtered (d : DFA (PadPair A)) (p : DFA A) : DFA (Pair A) :=
  conj (wild d) (preMap (cursor p) Prod.fst)

def symFiltered (d : DFA (PadPair A)) (p : DFA A) : DFA (Pair A) :=
  either (filtered d p) (preMap (filtered d p) Prod.swap)

theorem filtered_ok [DecidableEq A] (s : List A) (p : DFA A) (hp : ∀ x, acc p x ↔ x=s)
    (d : DFA (PadPair A)) (w : List (Pair A)) :
    acc (filtered d p) w ↔ acc (directedCompiler 2 s d) w := by
  rw [filtered,both,preMap_ok,cursor_ok,hp,wild_ok]
  constructor
  · rintro ⟨⟨v,hv⟩,he⟩
    rwa [←he,fieldExtract v d w hv]
  · intro h; exact ⟨⟨s,h⟩,fieldExtract s d w h⟩

theorem symFiltered_ok [DecidableEq A] (s : List A) (p : DFA A) (hp : ∀ x, acc p x ↔ x=s)
    (d : DFA (PadPair A)) (w : List (Pair A)) :
    acc (symFiltered d p) w ↔ acc (symCompiler 2 s d) w := by
  simp only [symFiltered,symCompiler,either_ok,preMap_ok,filtered_ok s p hp]

#print axioms symFiltered_ok
end C2Filter
