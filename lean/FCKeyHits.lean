import FCKey
namespace FCKey
open Tape FCWidth FCSwitch FCTapeAdapter
variable {A P Q G : Type}

theorem finishes_forward (D : Input P Q G) (i : Key D) (T : ℕ) (p : ℕ → State D i)
    (ha : D.m.act (p T).val.q (p T).val.head = none)
    (hs : ∀ j < T, clipped D.m (p j).val = some (p (j+1)).val) :
    FCBounded.finishes D.m (p 0).val := by
  induction T generalizing p with
  | zero => exact ⟨0,_,rfl,ha⟩
  | succ T ih =>
    obtain ⟨n,d,hn,hf⟩ := ih (fun i => p (i+1)) ha (fun j hj => hs _ (Nat.succ_lt_succ hj))
    exact ⟨n+1,d,by rw [Frames.run,hs 0 (Nat.succ_pos T)]; exact hn,hf⟩

theorem hits (D : Input P Q G) (I : Init D) (i : Key D) (y : State D i) :
    Hits (machine D I i) y ↔ FCBounded.finishes D.m y.val := by
  constructor
  · rintro ⟨T,p,hp,ha,hs⟩
    have h := finishes_forward D i T p ha hs
    rw [hp] at h
    exact h
  · rintro ⟨n,d,hn,hf⟩
    induction n generalizing y with
    | zero =>
      obtain rfl := Option.some.inj hn
      exact accept_hits _ hf
    | succ n ih =>
      cases he : clipped D.m y.val with
      | none => simp [Frames.run,he] at hn
      | some z =>
        let z' : State D i := ⟨z,(FCBounded.clipped_width D.m _ _ he).trans y.property⟩
        exact (hits_step (machine D I i) (x:=y) (y:=z') he).mpr
          (ih z' (by simpa [Frames.run,he] using hn))

noncomputable def L (D : Setup A Q G) := lib (input D) (init D)

theorem success (D : Setup A Q G) (n : ℕ) :
    (0 < n ∧ ∃ t, Frames.run (next D.m) (base D n) t = none) ↔
     ∃ i, (L D).n i = n ∧ Hits ((L D).switch i) ((L D).switch i).start := by
  rw [FCAssemble.last,halts_exact]
  constructor
  · rintro ⟨hn,W,hw,h⟩
    let b := W - width (base D n)
    let i : Key (input D) := ⟨key D.s n b, (keys_ok D.a D.s _).mpr ⟨n,b,hn,rfl⟩⟩
    refine ⟨i,keyCount D.s n b,(hits (input D) (init D) i ((init D).state i)).mpr ?_⟩
    rw [init_eq D i n b rfl]
    exact h
  · rintro ⟨i,hn,h⟩
    change Key (input D) at i
    obtain ⟨m,b,hm,he⟩ := (keys_ok D.a D.s i.val).mp i.property
    change count i.val = n at hn
    rw [he,keyCount] at hn
    subst m
    have hf := (hits (input D) (init D) i ((init D).state i)).mp h
    rw [init_eq D i n b he] at hf
    refine ⟨hm,width (base D n)+b,Nat.le_add_right ..,?_⟩
    rw [Nat.add_sub_cancel_left]
    exact hf
end FCKey
#print axioms FCKey.success
