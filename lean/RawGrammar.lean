import RawDegree
import RawAssembly

namespace RawGrammar
open Machines RawAssembly RawDegree LinearDegree RevTape RawScanners
variable {A Q G : Type}

def runs (p : DFA (A × A)) (x y : List A) :=
  ∃ w, acc p w ∧ w.map Prod.fst=x ∧ w.map Prod.snd=y

theorem zip_eq (w : List (A × A)) : List.zip (w.map Prod.fst) (w.map Prod.snd)=w := by
  induction w <;> simp_all

theorem zip_maps (x y : List A) (h : x.length=y.length) :
    (List.zip x y).map Prod.fst=x ∧ (List.zip x y).map Prod.snd=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at h
    | cons b y => simpa using ih y (by simpa using h)

theorem runs_zip (p : DFA (A × A)) (x y : List A) :
    runs p x y ↔ x.length=y.length ∧ acc p (List.zip x y) := by
  constructor
  · rintro ⟨w,h,rfl,rfl⟩
    simp [zip_eq,h]
  · rintro ⟨hl,h⟩
    exact ⟨_,h,zip_maps x y hl⟩

theorem runs_cat (p q : DFA (A × A)) (x y : List A) :
    runs (cat p q) x y ↔ ∃ a b c d, runs p a b ∧ runs q c d ∧ x=a++c ∧ y=b++d := by
  constructor
  · rintro ⟨w,h,rfl,rfl⟩
    obtain ⟨u,v,rfl,hu,hv⟩ := (cat_ok _ _ _).mp h
    exact ⟨_,_,_,_,⟨_,hu,rfl,rfl⟩,⟨_,hv,rfl,rfl⟩,List.map_append ..,List.map_append ..⟩
  · rintro ⟨_,_,_,_,⟨u,hu,rfl,rfl⟩,⟨v,hv,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨_,(cat_ok p q _).mpr ⟨u,v,rfl,hu,hv⟩,List.map_append ..,List.map_append ..⟩

def blankTest : Symbol Q G → Bool
  | .blank => true
  | _ => false

abbrev M (Q G : Type) := DFA (Symbol Q G × Symbol Q G)
def pads : M Q G :=
  ⟨_,RawScanners.boolTable,true,fun q a => q && blankTest a.1 && blankTest a.2,id⟩

theorem pads_ok (w : List (Symbol Q G × Symbol Q G)) :
    acc pads w ↔ ∃ n, w=List.replicate n (.blank,.blank) := by
  have hf (q : Bool) : w.foldl pads.step q = (q && w.all (fun a => blankTest a.1 && blankTest a.2)) := by
    induction w generalizing q with
    | nil => simp
    | cons a w ih => rw [List.foldl_cons,ih];simp [pads,Bool.and_assoc]
  change w.foldl pads.step true = true ↔ _
  rw [hf,Bool.true_and]
  clear hf
  induction w with
  | nil => exact ⟨fun _ => ⟨0,rfl⟩,fun _ => rfl⟩
  | cons a w ih =>
    have hp : (blankTest a.1 && blankTest a.2) = true ↔ a = (.blank,.blank) := by
      obtain ⟨x,y⟩ := a
      cases x <;> cases y <;> simp [blankTest]
    rw [List.all_cons,Bool.and_eq_true,hp,ih]
    constructor
    · rintro ⟨rfl,n,rfl⟩;exact ⟨n+1,List.replicate_succ.symm⟩
    · rintro ⟨_|n,h⟩
      · simp at h
      · rw [List.replicate_succ] at h
        exact ⟨(List.cons.inj h).1,n,(List.cons.inj h).2⟩

theorem runs_pads (x y : Text Q G) :
    runs pads x y ↔ ∃ n, x=List.replicate n .blank ∧ y=List.replicate n .blank := by
  constructor
  · rintro ⟨w,h,rfl,rfl⟩
    obtain ⟨n,rfl⟩ := (pads_ok w).mp h
    exact ⟨n,by simp,by simp⟩
  · rintro ⟨n,rfl,rfl⟩
    exact ⟨_,(pads_ok _).mpr ⟨n,rfl⟩,by simp,by simp⟩

def Init (s : Tape.Config Q G) (p : M Q G) := ∀ x y, runs p x y ↔
  ∃ u, I s u ∧ x=row u ∧ y=List.replicate u.size .blank
def Final (s : Tape.Config Q G) (p : M Q G) := ∀ x y, runs p x y ↔
  ∃ z, Z s z ∧ x=List.replicate z.size .blank ∧ y=row z
def Middle (m : Tape.Machine Q G) (p : M Q G) := ∀ x y, runs p x y ↔
  ∃ u v, J m v u ∧ x=row u ∧ y=row v

theorem jointSnoc {C : Type} {r : Rules C} {xs ys : List (History.Row C)} {u v : History.Row C}
    (h : Joint r xs ys) (hj : r.J v u) : Joint r (xs++[u]) (ys++[v]) := by
  induction h with
  | nil => exact .cons hj .nil
  | cons h _ ih => exact .cons h ih

theorem runs_mid {m : Tape.Machine Q G} (s : Tape.Config Q G) {j : M Q G} (hj : Middle m j)
    (x y : Text Q G) :
    runs (star j) x y ↔ ∃ xs ys, Joint (original m s) xs ys ∧ x=xs.flatMap row ∧ y=ys.flatMap row := by
  constructor
  · rintro ⟨w,h,rfl,rfl⟩
    rw [star_ok] at h
    induction h with
    | nil => exact ⟨[],[],.nil,rfl,rfl⟩
    | @snoc a b _ _ hb ih =>
      obtain ⟨xs,ys,hh,hx,hy⟩ := ih
      obtain ⟨u,v,ha,hu,hv⟩ := (hj _ _).mp ⟨b,hb,rfl,rfl⟩
      exact ⟨_,_,jointSnoc hh (u:=u) (v:=v) ha,by simp [hx,hu],by simp [hy,hv]⟩
  · rintro ⟨_,_,h,rfl,rfl⟩
    induction h with
    | nil => exact ⟨[],(star_ok _ _).mpr .nil,rfl,rfl⟩
    | @cons u v xs ys hh _ ih =>
      obtain ⟨a,ha,hx,hy⟩ := ih
      obtain ⟨b,hb,hu,hv⟩ := (hj _ _).mpr ⟨u,v,hh,rfl,rfl⟩
      have hn : b≠[] := by intro he; simp [he,RawDegree.row] at hu
      exact ⟨_,(star_ok _ _).mpr (star_prepend _ hb hn ((star_ok _ _).mp ha)),
        by simp [hx,hu],by simp [hy,hv]⟩

theorem add_rep (m n : Nat) (a : A) : List.replicate (m+n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]

def direct (i j f : M Q G) := cat pads (cat i (cat (star j) (cat f pads)))
def graph (i j f : M Q G) := either (direct i j f) (preMap (direct i j f) Prod.swap)

theorem direct_ok {m : Tape.Machine Q G} {s : Tape.Config Q G} {i j f : M Q G}
    (hi : Init s i) (hj : Middle m j) (hf : Final s f) (x y : Text Q G) :
    runs (direct i j f) x y ↔ arc m s x y := by
  unfold Init at hi
  unfold Final at hf
  simp only [direct,runs_cat,runs_pads,hi,runs_mid s hj,hf]
  constructor
  · rintro ⟨_,_,_,_,⟨a,rfl,rfl⟩,⟨_,_,_,_,⟨u,hu,rfl,rfl⟩,⟨_,_,_,_,⟨xs,ys,h,rfl,rfl⟩,
      ⟨_,_,_,_,⟨z,hz,rfl,rfl⟩,⟨b,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩
    exact ⟨_,_,.pack a b u z xs ys hu hz h,
      by simp only [encode,padWord,add_rep,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc],by simp only [encode,padWord,add_rep,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc]⟩
  · rintro ⟨u,v,h,rfl,rfl⟩
    cases h with
    | pack a b u z xs ys hu hz h =>
      refine ⟨_,_,_,_,⟨a,rfl,rfl⟩,⟨_,_,_,_,⟨u,hu,rfl,rfl⟩,⟨_,_,_,_,⟨xs,ys,h,rfl,rfl⟩,
        ⟨_,_,_,_,⟨z,hz,rfl,rfl⟩,⟨b,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,rfl,rfl⟩,?_,?_⟩ <;>
        simp only [encode,padWord,add_rep,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,List.append_nil,List.append_assoc]

theorem graph_ok {m : Tape.Machine Q G} {s : Tape.Config Q G} {i j f : M Q G}
    (hi : Init s i) (hj : Middle m j) (hf : Final s f) (x y : Text Q G) :
    (x.length=y.length ∧ acc (graph i j f) (x.zip y)) ↔ edge m s x y := by
  simp only [graph,either_ok,preMap_ok,map_zip_swap,edge,←direct_ok hi hj hf,runs_zip]
  constructor
  · rintro ⟨h,hx|hy⟩
    · exact Or.inl ⟨h,hx⟩
    · exact Or.inr ⟨h.symm,hy⟩
  · rintro (⟨h,hx⟩|⟨h,hy⟩)
    · exact ⟨h,Or.inl hx⟩
    · exact ⟨h.symm,Or.inr hy⟩

#print axioms graph_ok
end RawGrammar
