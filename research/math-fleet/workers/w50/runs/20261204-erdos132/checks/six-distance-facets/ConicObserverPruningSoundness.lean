import ConicObserverPruningInputs
import PhysicalConicObserverSoundness

namespace Erdos132.ConicForest
open Erdos132.RealRootCover (Coeffs val val_agree)
open Erdos132.ConicFrame (Diagram)
open Erdos132.ConicSpokes (Anchor Pencil evalP GoodPalette)

private theorem getD_mem {α : Type} (xs : List α) (j : Nat) (d : α) (h : j<xs.length) :
    xs.getD j d∈xs := by
  induction xs generalizing j with
  | nil => simp at h
  | cons a xs ih =>
    cases j with
    | zero => exact .head _
    | succ j => exact .tail _ (ih j (by simpa using h))

theorem blocker_nonzero (C : Diagram) (t : ℝ) (physical : GoodPalette C t) (j : Nat)
    (bound : j<(badList C).length) : val t ((badList C).getD j [])≠0 := by
  have member:=getD_mem (badList C) j [] bound
  obtain ⟨b,hb,eq⟩:=List.mem_map.mp member
  rw [←eq]
  cases b with
  | common => exact physical.1
  | radius i => exact physical.2.1 i
  | gap i j =>
    have neq : i≠j:=of_decide_eq_true (List.all_eq_true.mp properBlockers _ hb)
    change val t (RealRootCover.sub _ _)≠0
    rw [ConicSpokes.val_sub]
    exact sub_ne_zero.mpr (physical.2.2 i j neq)

theorem initial_sound (t z : ℝ) (A : Anchor)
    (circle : val t A.c₀+val t A.c₁*z+val t A.c₂*z^2=0) : val t (initial A)=0 := by
  unfold initial
  split
  next h =>
    obtain ⟨b,c⟩:=Bool.and_eq_true_iff.mp h
    have b0 : val t A.c₁=0:=val_agree t _ _ b
    have c0 : val t A.c₂=0:=val_agree t _ _ c
    simpa only [b0,c0,zero_mul,add_zero] using circle
  next => rfl

theorem constraints_sound (t z : ℝ) (A : Anchor) (L : Pencil) (previous : List Pencil)
    (circle : val t A.c₀+val t A.c₁*z+val t A.c₂*z^2=0)
    (measured : evalP t z L=0) (old : ∀ p∈previous,evalP t z p=0) :
    ∀ f∈constraints A L previous,val t f=0 := by
  intro f h
  rcases List.mem_cons.mp h with same|more
  · subst f
    unfold primary
    split
    next zero =>
      have d : val t L.delta=0:=val_agree t _ _ zero
      simpa only [evalP,d,zero_mul,add_zero] using measured
    next => exact ConicSpokes.mixed_vanishes A L t z circle measured
  · obtain ⟨p,hp,rfl⟩:=List.mem_map.mp more
    exact ConicSpokes.pair_vanishes L p t z measured (old p hp)

end Erdos132.ConicForest
#print axioms Erdos132.ConicForest.blocker_nonzero
#print axioms Erdos132.ConicForest.initial_sound
#print axioms Erdos132.ConicForest.constraints_sound
