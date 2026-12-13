import RevForest
namespace RevTape
open LinearDegree RawDegree History Machines
variable {Q G : Type}

noncomputable section
open Classical
/-- Count the initial successful segment, not all successful tests. -/
def hits (m : Tape.Machine Q G) (s : Tape.Config Q G) (i : Nat) : List (R Q G) → Nat
  | [] => 0
  | x::xs => if hit m s i x then 1+hits m s (i+1) xs else 0

theorem hits_shift (m : Tape.Machine Q G) (s : Tape.Config Q G) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t)
    {xs ys : List (R Q G)} (j : Joint (original m s) xs ys)
    (z : R Q G) (i : Nat) (hl : 2*t+4<i+ys.length) :
    hits m s i (ys++[z]) = hits m s (i+1) xs := by
  induction j generalizing i with
  | nil =>
    simp at hl
    have hbad : ¬ hit m s i z := by
      rintro ⟨a,h,w⟩
      have := stop_bound m s t ht h w
      omega
    simp [hits,hbad]
  | @cons x y xs ys h _ ih =>
    simp only [List.cons_append,hits,shifted_hit m s i h,ih (i+1) (by simp at hl; omega)]

noncomputable def haltColor (m : Tape.Machine Q G) (s : Tape.Config Q G) (t : Nat)
    (w : Layout Q G) : Nat :=
  if 2*t+5 < w.data.length then hits m s 0 w.data % 2 else color w

theorem halt_lt (m : Tape.Machine Q G) (s : Tape.Config Q G) (t : Nat)
    (w : Layout Q G) : haltColor m s t w < 2 := by
  unfold haltColor
  split <;> exact Nat.mod_lt _ (by decide)

theorem halt_two (m : Tape.Machine Q G) (s : Tape.Config Q G) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t) {x y : Layout Q G}
    (a : Arc (original m s) x y) : haltColor m s t x ≠ haltColor m s t y := by
  have hc := ordinaryTwo a
  cases a with
  | pack a b u z xs ys hu hz h =>
    have hl := jointLength _ h
    have h0 : hit m s 0 u := ⟨u,hu,.nil _⟩
    simp only [haltColor,List.length_cons,List.length_append,List.length_nil,hl]
    by_cases hh : 2*t+5 < ys.length+1
    · simp only [if_pos hh,hits,h0,if_true,hits_shift m s t ht h z 0 (by omega)]
      omega
    · simp only [if_neg hh]
      exact hc

noncomputable def haltRaw (m : Tape.Machine Q G) (s : Tape.Config Q G) (t : Nat)
    (w : Text Q G) : Fin 2 :=
  ⟨haltColor m s t (parse w),halt_lt ..⟩

theorem halt_raw_two (m : Tape.Machine Q G) (s : Tape.Config Q G) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t) {x y : Text Q G}
    (h : edge m s x y) : haltRaw m s t x ≠ haltRaw m s t y := by
  have hh := (decoded h).1
  intro he
  exact hh.elim (fun h => halt_two _ _ _ ht h (congrArg Fin.val he))
    (fun h => halt_two _ _ _ ht h (congrArg Fin.val he.symm))

end

/- The stack/phase/D tests, including endpoint equality on actual finite tape words,
    are effective on every parsed row. -/
section
variable [DecidableEq Q] [DecidableEq G]
def marked (s : Tape.Config Q G) (x : R Q G) : Bool :=
  match x.payload.1 with
  | .down => decide (x.size=2*((x.size-6)/2)+6 ∧ Tape.width s ≤ x.size-2 ∧
      x.tick=x.size-2 ∧ x.payload.2.level=0 ∧ x.payload.2.stack=[] ∧
      Tape.encode x.payload.2.state=Tape.encode s)
  | _ => false

theorem marked_ok (s : Tape.Config Q G) (x : R Q G) : marked s x=true ↔ Z s x := by
  constructor
  · obtain ⟨⟨p,⟨c,st,i⟩⟩,t,l⟩ := x
    cases p <;> simp [marked]
    intro h hw ht hi he hc
    have hs : c=s := Option.some.inj ((Tape.recover c).symm.trans
      ((congrArg (Tape.decodeAux []) hc).trans (Tape.recover s)))
    subst c i st
    refine ⟨(l-6)/2,by omega,?_⟩
    simp only [last,frame,empty,Row.mk.injEq]
    exact ⟨trivial,by omega,h⟩
  · rintro ⟨n,hw,rfl⟩
    simp [marked,last,frame,empty]
    omega

def trimData (s : Tape.Config Q G) : List (R Q G) → List (R Q G)
  | [] => []
  | r::rs => if marked s r then [r] else r::trimData s rs

def trim (s : Tape.Config Q G) (w : Layout Q G) : Layout Q G :=
  ⟨w.pre,trimData s w.data,0⟩

theorem trim_end (s : Tape.Config Q G) (xs : List (R Q G))
    (h : ∀ r ∈ xs, ¬Z s r) (z : R Q G) (hz : Z s z) (ts : List (R Q G)) :
    trimData s (xs++z::ts) = xs++[z] := by
  induction xs with
  | nil => simp [trimData,(marked_ok _ _).mpr hz]
  | cons r rs ih =>
    have n : marked s r ≠ true := fun a => h r List.mem_cons_self ((marked_ok ..).mp a)
    simp only [List.cons_append,trimData,if_neg n,ih (fun _ hr => h _ (List.mem_cons_of_mem _ hr))]

theorem trim_merger {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y : Layout Q G}
    (h : Merger m s x y) :
    ∃ x' y', Arc (original m s) x' y' ∧ trim s x = ⟨x'.pre,x'.data,0⟩ ∧
      trim s y = ⟨y'.pre,y'.data,0⟩ := by
  cases h with
  | pack a u z t xs ys ts bs hu hz ht hp j b =>
    refine ⟨_,_,Arc.pack a 0 u t _ _ hu ht j,?_,?_⟩
    · unfold trim; rw [trim_end s _ hp z hz]; rfl
    · simp only [trim,trim_end s _ (prior j) t ht]

noncomputable def haltMerge (m : Tape.Machine Q G) (s : Tape.Config Q G) (t : Nat)
    (w : Text Q G) : Fin 2 :=
  ⟨haltColor m s t (trim s (parse w)),halt_lt ..⟩

theorem halt_merger_two (m : Tape.Machine Q G) (s : Tape.Config Q G) (t : Nat)
    (ht : TerminalAt (Frames.step (Tape.next m)) s t) {x y : Text Q G}
    (h : mergerRaw m s x y) : haltMerge m s t x ≠ haltMerge m s t y := by
  obtain ⟨u,v,a,rfl,rfl⟩ := h
  obtain ⟨x',y',e,hx,hy⟩ := trim_merger a
  intro he
  have hh := congrArg Fin.val he
  simp only [haltMerge,parse_ok u a.ok.1,parse_ok v a.ok.2.1,hx,hy] at hh
  exact halt_two m s t ht e hh

def trailing (s : Tape.Config Q G) (l : List (R Q G)) :=
  (l.reverse.takeWhile (marked s)).length

theorem suffix_count (s : Tape.Config Q G) (xs ys : List (R Q G))
    (h : ∀ x ∈ xs, ¬Z s x) (k : ∀ y ∈ ys, Z s y) :
    trailing s (xs++ys) = ys.length := by
  have hp : xs.reverse.takeWhile (marked s)=[] := by
    have hh : ∀ x ∈ xs.reverse, marked s x ≠ true :=
      fun x hx hm => h x (List.mem_reverse.mp hx) ((marked_ok ..).mp hm)
    cases g : xs.reverse with
    | nil => rfl
    | cons u us => rw [g] at hh; simp [hh u List.mem_cons_self]
  have hq : ∀ w : List (R Q G), (∀ y ∈ w, Z s y) →
      (w++xs.reverse).takeWhile (marked s)=w := by
    intro w
    induction w with
    | nil => simpa using hp
    | cons y ys ih =>
      intro k
      have hy := (marked_ok ..).mpr (k _ List.mem_cons_self)
      simp [hy,ih (fun _ hm => k _ (List.mem_cons_of_mem _ hm))]
  simp [trailing,hq ys.reverse (fun _ hy => k _ (List.mem_reverse.mp hy))]

theorem halves {m : Tape.Machine Q G} {s : Tape.Config Q G} {x y : Text Q G}
    (h : mergerRaw m s x y) :
    trailing s (parse x).data=2*trailing s (parse y).data ∧
    0<trailing s (parse y).data ∧ trailing s (parse x).data≤x.length := by
  obtain ⟨u,v,a,rfl,rfl⟩ := h
  rw [parse_ok u a.ok.1,parse_ok v a.ok.2.1]
  have hl : trailing s u.data≤(encode u).length := by
    have h := (row_lengths u.data a.ok.1.2).2
    have he : trailing s u.data≤u.data.length := by
      unfold trailing
      have hle : ∀ w : List (R Q G), (w.takeWhile (marked s)).length ≤ w.length := by
        intro w
        induction w with
        | nil => simp
        | cons r rs ih => cases hh : marked s r <;> simp [hh,ih]
      exact Nat.le_trans (hle _) (Nat.le_of_eq List.length_reverse)
    simp only [encode,padWord,List.length_append,List.length_replicate]
    omega
  refine ⟨?_,?_,hl⟩ <;> cases a with
  | pack a u z t xs ys ts bs hu hz ht hp j b =>
    obtain ⟨h1,h2,h3,_⟩ := b.ok
    have h4 : ∀ r ∈ z::t::ts, Z s r := by simp [hz,ht]; exact h1
    have h5 : ∀ r ∈ t::bs, Z s r := by simp [ht]; exact h2
    simp only [suffix_count s _ _ hp h4,suffix_count s _ _ (prior j) h5,List.length_cons]
    omega

end
#print axioms halt_two
#print axioms halt_raw_two
#print axioms halt_merger_two
#print axioms halves
end RevTape
