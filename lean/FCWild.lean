import FCComplete
import FCAmbient
namespace FCWild
open Machines FCUniversal FCKey FCTapeAdapter FCSwitch A07Standard FCGirth FCRawIso
variable {A Q G : Type} (D : Setup A Q G)
def wild : Input (Tag A) Q G := {input D with keys := shape D.a}

theorem chooseState (i : Key (wild D)) :
    ∃ x : State (wild D) i, x.val.q = D.m.start ∧ D.m.act x.val.q x.val.head ≠ none ∧
      ∀ y : State (wild D) i, acc (wild D).first (name (wild D) i y) ↔ y = x := by
  obtain ⟨s,n,b,hn,hi⟩ := (shape_ok D.a i.val).mp i.property
  let D' := {D with s:=s}
  let j : Key (input D') := ⟨i.val,(keys_ok D.a s i.val).mpr ⟨n,b,hn,hi⟩⟩
  refine ⟨(init D').state j,?_,(init D').live j,fun y => (init D').ok j y⟩
  change ((init D').state j).val.q = D.m.start
  rw [init_eq D' j n b hi]
  rfl

noncomputable def firstState : Init (wild D) where
  state i := Classical.choose (chooseState D i)
  live i := (Classical.choose_spec (chooseState D i)).2.1
  ok i := (Classical.choose_spec (chooseState D i)).2.2

variable (r : ℕ) (hr : 0 < r) (q : Table Q) (g : Table TapeAlphabet)
  (S : FoldedTape.Source Q TapeAlphabet) (e : ℕ)

noncomputable abbrev Wide := lib (wild D) (firstState D)

noncomputable def delayAll (i : Key (wild (make r q g S e hr))) :
    Prelude ((Wide (make r q g S e hr)).switch i) r where
  d x := x.val.q.1.val
  start := by
    have h := (Classical.choose_spec (chooseState (make r q g S e hr) i)).1
    exact congrArg (fun x : Q' Q r => x.1.val) h
  endpt x h := late r (FoldedTape.folded S) (.inr (S.start,false)) x.val h
  slow x y h := increments r (FoldedTape.folded S) (.inr (S.start,false)) x.val y.val h

theorem safeImage {X Y : Type} (E : X → X → Prop) (R : Y → Y → Prop) (f : X → Y)
    (hf : Function.Injective f)
    (hp : ∀ a b, R a b ↔ ∃ x y, f x = a ∧ f y = b ∧ E x y)
    {n : ℕ} (h : Safe E n) : Safe R n := by
  classical
  intro m a w hm
  have nne : Nonempty X := by
    cases w with
    | nil => contradiction
    | step _ z => obtain ⟨x,_⟩ := (hp ..).mp z; exact ⟨x⟩
  apply h m (Function.invFun f a) _ hm
  refine mapWalk (Function.invFun f) ?_ w
  intro b c he
  obtain ⟨x,y,rfl,rfl,hxy⟩ := (hp ..).mp he
  rw [Function.leftInverse_invFun hf x,Function.leftInverse_invFun hf y]
  exact hxy

theorem ambient_odd :
    Safe (FCAmbient.ambient (make r q g S e hr)) (2*r+1) := by
  let D := make r q g S e hr
  let P := presentation (wild D) (firstState D)
  let T := FCDisplay.tapeTrack (wild D) (firstState D) marks (fun _ => rfl)
  exact safeImage (Full (Wide D)) (FCAmbient.ambient D) (bits eligible P T)
    (injective eligible P T) (binary_total eligible P T)
    (isolatedGirth _ (delayAll r hr q g S e))

#print axioms ambient_odd
end FCWild
