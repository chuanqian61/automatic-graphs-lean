import FCGuard
import FCWordDFA
namespace FCUniversal
open FCKey Machines RawScanners TapePatterns RawAssembly FCRawSwitch FCSlotDFA FCWordDFA FCSegments
variable {A Q G : Type}
abbrev Symbol (A Q G : Type) := FCTapeAdapter.Cell (Tag A) Q G
abbrev Col (A Q G : Type) := FCSlotDFA.Cell (Symbol A Q G)
abbrev Letter (A Q G : Type) := Option (Col A Q G)
def extract : Tag A → Option A
  | .data a => some a
  | _ => none
def dataDFA : DFA (Tag A) := allBy fun t => (extract t).isSome

theorem data_ok (x : List (Tag A)) :
    acc dataDFA x ↔ ∃ s : List A, x = s.map Tag.data := by
  rw [dataDFA,allBy_correct]
  constructor
  · intro h
    refine ⟨x.filterMap extract,?_⟩
    induction x with
    | nil => rfl
    | cons a x ih =>
      have h0 := h a List.mem_cons_self
      have ht := ih (fun t ht => h _ (List.mem_cons_of_mem _ ht))
      cases a <;> try contradiction

      simp only [List.filterMap_cons,extract,List.map_cons]
      rw [←ht]
  · rintro ⟨s,rfl⟩ p h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl

def shape (T : Table A) : DFA (Tag A) :=
  let t := FCKey.alphabet T
  cat (wordDFA t [.head,.mark]) (cat (repeatDFA t .mark)
    (cat (wordDFA t [.delim]) (cat dataDFA (repeatDFA t .pad))))

theorem shape_ok (T : Table A) (x : List (Tag A)) :
    acc (shape T) x ↔ ∃ s n b, 0<n ∧ x = key s n b := by
  simp only [shape,cat_ok,exactWord,repeat_ok,data_ok]
  constructor
  · rintro ⟨_,_,rfl,rfl,_,_,rfl,⟨j,rfl⟩,_,_,rfl,rfl,_,_,rfl,⟨s,rfl⟩,⟨b,rfl⟩⟩
    exact ⟨s,j+1,b,Nat.succ_pos _,by simp [key,List.replicate_succ]⟩
  · rintro ⟨s,n,b,hn,rfl⟩
    cases n with
    | zero => omega
    | succ j =>
      refine ⟨[.head,.mark],_,?_,rfl,List.replicate j .mark,_,rfl,⟨j,rfl⟩,
        [.delim],_,rfl,rfl,s.map Tag.data,List.replicate b .pad,rfl,⟨s,rfl⟩,⟨b,rfl⟩⟩
      simp [key,List.replicate_succ]

theorem extract_key (s : List A) (n b : ℕ) :
    (key s n b).filterMap extract = s := by
  have hm : (List.replicate n (.mark : Tag A)).filterMap extract = [] := by
    induction n <;> simp_all [List.replicate_succ,extract]
  have hb : (List.replicate b (.pad : Tag A)).filterMap extract = [] := by
    induction b <;> simp_all [List.replicate_succ,extract]
  have hd : (s.map Tag.data).filterMap extract = s := by
    induction s <;> simp_all [extract]
  simp [key,List.filterMap_append,hm,hb,hd,extract]

theorem key_exact (T : Table A) (s : List A) (w : List (Tag A)) :
    acc (keys T s) w ↔ acc (shape T) w ∧ w.filterMap extract = s := by
  rw [keys_ok,shape_ok]
  constructor
  · rintro ⟨n,b,hn,rfl⟩
    exact ⟨⟨s,n,b,hn,rfl⟩,extract_key ..⟩
  · rintro ⟨⟨t,n,b,hn,rfl⟩,h⟩
    rw [extract_key] at h
    exact ⟨n,b,hn,by rw [h]⟩

variable (D : Setup A Q G)
def fixed := FCTapeAdapter.source (input D)
def atlas := FCTapeAdapter.source {input D with keys := shape D.a}

def readKey (x : List (Symbol A Q G)) := x.map Prod.fst
def eligible (x : Symbol A Q G) := marks x.1

theorem cfg (x : List (Symbol A Q G)) :
    acc (fixed D).cfg x ↔ acc (atlas D).cfg x ∧ (readKey x).filterMap extract = D.s := by
  simp only [fixed,atlas,input,FCTapeAdapter.source,both,preMap_ok,key_exact,readKey]
  exact ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem same (x y : List (Symbol A Q G)) (h : Same (fixed D) x y) :
    readKey x = readKey y := by
  have hp : ((x.zip y).map fun p => (p.1.1,p.2.1)) = (readKey x).zip (readKey y) :=
    BC73Raw.map_zip_pair Prod.fst Prod.fst x y
  obtain ⟨hl,he⟩ := h
  simp only [fixed,input,FCTapeAdapter.source,preMap_ok,hp] at he
  exact (FCRawSwitch.eq_ok (FCKey.alphabet D.a) _ _ (by simp [readKey,hl])).mp he

theorem outgoing (x : List (Symbol A Q G)) (h : (readKey x).filterMap extract = D.s) :
    HasSucc (fixed D) x ↔ HasSucc (atlas D) x := by
  apply exists_congr
  intro y
  apply and_congr_right
  intro he
  rw [cfg,←same D x y he,h]
  exact and_congr (and_iff_left rfl) Iff.rfl

theorem legal (b : Bool) (x : Word (Symbol A Q G)) :
    Valid (fixed D) b x ↔
      Valid (atlas D) b x ∧ (readKey (payload x)).filterMap extract = D.s := by
  unfold Valid
  rw [cfg]
  constructor
  · rintro ⟨hn,hb,⟨hc,he⟩,hs⟩
    exact ⟨⟨hn,hb,hc,fun h => (outgoing D _ he).mp (hs h)⟩,he⟩
  · rintro ⟨⟨hn,hb,hc,hs⟩,he⟩
    exact ⟨hn,hb,⟨hc,he⟩,fun h => (outgoing D _ he).mpr (hs h)⟩

def reads (x : Slot (Symbol A Q G)) := (readKey (payload (FCSlotDFA.base x))).filterMap extract

theorem good (x : Slot (Symbol A Q G)) :
    Good (fixed D) eligible x ↔ Good (atlas D) eligible x ∧ reads x = D.s := by
  unfold Good reads
  rw [legal,legal]; tauto

theorem arc_ok (x y : Word (Symbol A Q G))
    (hx : (readKey (payload x)).filterMap extract = D.s)
    (hy : (readKey (payload y)).filterMap extract = D.s) :
    Arc (fixed D) x y ↔ Arc (atlas D) x y := by
  simp only [Arc,legal,hx,hy,and_true]
  rfl

theorem pass (w : Duo (Symbol A Q G))
    (hx : reads (left w) = D.s) (hy : reads (right w) = D.s) :
    Pass (fixed D) eligible w ↔ Pass (atlas D) eligible w := by
  simp only [Pass,good,hx,hy,and_true,FCRawSwitch.Edge,
    arc_ok D _ _ hx hy,arc_ok D _ _ hy hx]
  rfl

end FCUniversal
#print axioms FCUniversal.pass
