import JCol

namespace JCompiler
open RawDegree JMotion RawGrammar RevTape Machines JTracks RawAssembly
variable {Q G : Type}

abbrev P (Q G : Type) := Symbol Q G × Symbol Q G

def make (k : K Q G) : P Q G := (.data k.2,.data k.1)
def read : P Q G → List (K Q G)
  | (.data b,.data a) => [(a,b)]
  | _ => []

def core (d : DFA (K Q G)) : M Q G :=
  conj (TapePatterns.allBy (fun a => !(read a).isEmpty)) (bindD d read)

theorem core_ok (d : DFA (K Q G)) (v : List (P Q G)) :
    acc (core d) v ↔ ∃ w, acc d w ∧ v=w.map make := by
  have valid (v : List (P Q G)) (h : ∀ a ∈ v, (!(read a).isEmpty) = true) :
      v=(v.flatMap read).map make := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      have ha := h a (by simp)
      have he := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
      obtain ⟨s,t⟩ := a
      cases s <;> cases t <;> simp [read,make] at ha ⊢
      exact he
  simp only [core,both,TapePatterns.allBy_correct,bind_ok]
  constructor
  · rintro ⟨h,hd⟩;exact ⟨_,hd,valid v h⟩
  · rintro ⟨w,hd,rfl⟩
    have hh : (w.map make).flatMap read = w := by
      clear hd valid
      induction w with
      | nil => rfl
      | cons a w ih => rw [List.map_cons,List.flatMap_cons,ih];rfl
    refine ⟨?_,by rwa [hh]⟩
    intro a ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    rfl

def phases : List Phase := [.up,.a,.b,.c,.down]
theorem all_phases (src : Phase) : src ∈ phases := by cases src <;>simp [phases]

def block (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (src dst : Phase) : M Q G :=
  let t := prod (RawClock.alphabet q g) (RawClock.alphabet q g)
  cat (TapePatterns.wordDFA t [(.head dst,.head src)]) (cat (core (JCol.dfa q g m src dst))
    (TapePatterns.wordDFA t [(.stop,.stop)]))
def scanner (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :=
  TapePatterns.unions (phases.flatMap fun src => phases.map fun dst => block q g m src dst)

theorem scanner_words (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (v : List (P Q G)) :
    acc (scanner q g m) v ↔ ∃ src dst w, acc (JCol.dfa q g m src dst) w ∧
      v=(.head dst,.head src)::(w.map make ++ [(.stop,.stop)]) := by
  simp only [scanner,TapePatterns.unionsOk,List.mem_flatMap,List.mem_map,all_phases,true_and]
  constructor
  · rintro ⟨d,⟨src,dst,rfl⟩,hd⟩
    simp only [block,cat_ok,TapePatterns.exactWord,core_ok] at hd
    obtain ⟨_,_,rfl,rfl,_,_,rfl,⟨w,h,rfl⟩,rfl⟩ := hd
    exact ⟨src,dst,w,h,rfl⟩
  · rintro ⟨src,dst,w,h,rfl⟩
    refine ⟨_,⟨src,dst,rfl⟩,?_⟩
    simp only [block,cat_ok,TapePatterns.exactWord,core_ok]
    exact ⟨_,_,rfl,rfl,_,_,rfl,⟨w,h,rfl⟩,rfl⟩

theorem scanner_ok (q : Table Q) (g : Table G) (m : Tape.Machine Q G) :
    Middle m (scanner q g m) := by
  intro x y
  constructor
  · rintro ⟨v,h,rfl,rfl⟩
    obtain ⟨src,dst,w,hd,hw⟩ := (scanner_words q g m v).mp h
    obtain ⟨u,v,hj,hs,ht,ha,hb⟩ := (JCol.dfa_ok q g m src dst w).mp hd
    rw [←hs,←ht] at hw
    rw [hw]
    refine ⟨v,u,hj,?_,?_⟩
    · simp [RawDegree.row,make,←hb,Function.comp_def]
    · simp [RawDegree.row,make,←ha,Function.comp_def]
  · rintro ⟨v,u,hj,rfl,rfl⟩
    have he : (cols u).length=(cols v).length := by simp [cols,(clock _ _ _ hj).2]
    obtain ⟨ha,hb⟩ := RawGrammar.zip_maps _ _ he
    have hd := (JCol.dfa_ok q g m _ _ _).mpr ⟨u,v,hj,rfl,rfl,ha,hb⟩
    refine ⟨_,(scanner_words ..).mpr ⟨_,_,_,hd,rfl⟩,?_,?_⟩
    · simp only [List.map_cons]
      rw [List.map_append]
      have hu := congrArg (List.map Symbol.data) hb
      simp only [List.map_map,Function.comp_def] at hu
      simp only [List.map_map,make,Function.comp_def,hu,RawDegree.row]
      rfl
    · simp only [List.map_cons]
      rw [List.map_append]
      have hu := congrArg (List.map Symbol.data) ha
      simp only [List.map_map,Function.comp_def] at hu
      simp only [List.map_map,make,Function.comp_def,hu,RawDegree.row]
      rfl

def compiler (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G) :=
  let a := RawClock.alphabet q g
  graph (RawEnds.initial a s) (scanner q g m) (RawEnds.ending a s)

theorem compiler_ok (q : Table Q) (g : Table G) (m : Tape.Machine Q G) (s : Tape.Config Q G)
    (x y : Text Q G) :
    (x.length=y.length ∧ acc (compiler q g m s) (List.zip x y)) ↔ edge m s x y :=
  graph_ok (RawEnds.init_ok _ s) (scanner_ok q g m) (RawEnds.final_ok _ s) x y
#print axioms compiler_ok
end JCompiler
