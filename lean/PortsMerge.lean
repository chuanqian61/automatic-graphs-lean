import PortsReal

namespace FixedSource
open A07Standard RevTape RawDegree Machines RawAssembly
variable {Q : Type} (S : FoldedTape.Source Q TapeAlphabet)
variable (a : Table (Sym Q))
def lead : List (Sym Q) :=
  [.head .down,firstData S true,fourth S true,fourth S true,fourth S true]

/-- Outgoing full tick, source width b+4, z+1 unused cells. Width is
not forced even for an already terminal row. -/
def finalBody (b z : ℕ) :=
  lead S ++ List.replicate b (alpha S true) ++ List.replicate (z+1) (beta true)
def terminal (b z : ℕ) := finalBody S b z ++ [.stop]

theorem physical (b n : ℕ) (hn : b<2*n) :
    RawDegree.row (last (seed S b) n) = terminal S b (2*n-b-1) := by
  rw [terminal_shape S b n hn,terminal,finalBody,show 2*n-b-1+1=2*n-b by omega]
  rfl

theorem terminal_length (b z : ℕ) : (terminal S b z).length=b+z+7 := by
  simp [terminal,finalBody,lead];omega

def pieceWord (f : Sym Q → Sym Q) (y : Sym Q) (b z : ℕ) : List (Pair Q) :=
  (finalBody S b z).map (fun c => (c,f c)) ++ [(.stop,y)]

def repeated {A : Type} (t : Table A) (x : A) := star (TapePatterns.wordDFA t [x])
theorem repeated_ok {A : Type} (t : Table A) (x : A) (w : List A) :
    acc (repeated t x) w ↔ ∃ n, w=List.replicate n x := by
  rw [repeated,star_ok]
  constructor
  · intro h
    induction h with
    | nil => exact ⟨0,rfl⟩
    | snoc _ _ h ih =>
      obtain ⟨n,rfl⟩ := ih
      exact ⟨n+1,by rw [(TapePatterns.exactWord ..).mp h,List.replicate_add];rfl⟩
  · rintro ⟨n,rfl⟩
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [List.replicate_add n 1]
      exact .snoc ih (by simp) ((TapePatterns.exactWord ..).mpr rfl)

def phaseDFA (f : Sym Q → Sym Q) (y : Sym Q) :=
  let t := prod a a
  let put := fun c => (c,f c)
  cat (TapePatterns.wordDFA t ((lead S).map put))
    (cat (repeated t (put (alpha S true)))
      (cat (repeated t (put (beta true)))
        (TapePatterns.wordDFA t [put (beta true),(.stop,y)])))

theorem piece_ok (f : Sym Q → Sym Q) (y : Sym Q) (w : List (Pair Q)) :
    acc (phaseDFA S a f y) w ↔ ∃ b z, w=pieceWord S f y b z := by
  simp only [phaseDFA,cat_ok,TapePatterns.exactWord,repeated_ok]
  constructor
  · rintro ⟨_,_,rfl,rfl,_,_,rfl,⟨b,rfl⟩,_,_,rfl,⟨z,rfl⟩,rfl⟩
    exact ⟨b,z,by simp [pieceWord,finalBody,List.map_replicate,List.replicate_add z 1,List.append_assoc]⟩
  · rintro ⟨b,z,rfl⟩
    simp only [pieceWord,finalBody,List.map_append,List.map_replicate,List.replicate_add z 1,
      List.append_assoc]
    exact ⟨_,_,rfl,rfl,_,_,rfl,⟨b,rfl⟩,_,_,rfl,⟨z,rfl⟩,rfl⟩

def merged := cat (phaseDFA S a id (beta true)) (phaseDFA S a (fun _ => beta true) .stop)
def mergedWord (b z c t : ℕ) :=
  pieceWord S id (beta true) b z ++ pieceWord S (fun _ => beta true) .stop c t

theorem merged_ok (w : List (Pair Q)) :
    acc (merged S a) w ↔ ∃ b z c t, w = mergedWord S b z c t := by
  simp only [merged,cat_ok,piece_ok]
  constructor
  · rintro ⟨_,_,rfl,⟨b,z,rfl⟩,⟨c,t,rfl⟩⟩
    exact ⟨b,z,c,t,rfl⟩
  · rintro ⟨b,z,c,t,rfl⟩
    exact ⟨_,_,rfl,⟨b,z,rfl⟩,⟨c,t,rfl⟩⟩

theorem upper (b z c t : ℕ) :
    (mergedWord S b z c t).map Prod.fst = terminal S b z ++ terminal S c t := by
  simp [mergedWord,pieceWord,terminal,Function.comp_def]

theorem lower (b z c t : ℕ) :
    (mergedWord S b z c t).map Prod.snd = terminal S b (z+(terminal S c t).length) := by
  have he : z + (terminal S c t).length + 1 = (z+1) + (1+(finalBody S c t).length) := by
    simp [terminal];omega
  rw [terminal,finalBody,he,List.replicate_add (z+1),List.replicate_add 1]
  simp [mergedWord,pieceWord,Function.comp_def,List.map_const',List.append_assoc,finalBody]
  rw [List.replicate_add (lead S).length,List.replicate_add c,List.append_assoc,List.append_assoc]

theorem merger_exact (x y : List (Sym Q)) :
    (∃ w, acc (merged S a) w ∧ w.map Prod.fst=x ∧ w.map Prod.snd=y) ↔
      ∃ b z c t, x = terminal S b z ++ terminal S c t ∧
        y = terminal S b (z+(terminal S c t).length) := by
  simp only [merged_ok]
  constructor
  · rintro ⟨_,⟨b,z,c,t,rfl⟩,rfl,rfl⟩
    exact ⟨b,z,c,t,upper ..,lower ..⟩
  · rintro ⟨b,z,c,t,rfl,rfl⟩
    exact ⟨_,⟨b,z,c,t,rfl⟩,upper ..,lower ..⟩

#print axioms physical
#print axioms merger_exact
end FixedSource
