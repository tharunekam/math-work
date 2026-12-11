import Mathlib

namespace Erdos552

/-- If each row must use a hole, and no hole can serve two rows, the
number of rows is at most the number of holes. This is the local
common-neighbor injection used for both cells and multi rows. -/
theorem hole_collision_card {ι : Type*} (P H : Finset ι)
    (R : ι → ι → Prop)
    (hcover : ∀ x ∈ P, ∃ z ∈ H, R x z)
    (hunique : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ H, R x z → R y z → x = y) :
    P.card ≤ H.card := by
  classical
  let f : ι → ι := fun x => if hx : x ∈ P then Classical.choose (hcover x hx) else x
  have hf : ∀ x ∈ P, f x ∈ H ∧ R x (f x) := by
    intro x hx
    simpa [f, hx] using Classical.choose_spec (hcover x hx)
  have hsub : P.image f ⊆ H := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
    exact (hf x hx).1
  have hinj : Set.InjOn f (↑P : Set ι) := by
    intro x hx y hy heq
    have hy' := (hf y hy).2
    rw [← heq] at hy'
    exact hunique x hx y hy (f x) (hf x hx).1 (hf x hx).2 hy'
  calc
    P.card = (P.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ H.card := Finset.card_le_card hsub

/-- A high marked coordinate would force every row of a private cell
or multi-neighborhood to meet a hole. The injection excludes that
coordinate when the row set is larger than the hole set. -/
theorem hole_collision_local_cap {ι : Type*} (P H : Finset ι)
    (R : ι → ι → Prop) (a u : ℤ)
    (hlarge : H.card < P.card)
    (hbudget : ∀ x ∈ P, a ≤ u ∨ ∃ z ∈ H, R x z)
    (hunique : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ H, R x z → R y z → x = y) :
    a ≤ u := by
  by_contra! hbad
  have hcover : ∀ x ∈ P, ∃ z ∈ H, R x z := by
    intro x hx
    exact (hbudget x hx).resolve_left (not_le.mpr hbad)
  exact (not_le_of_gt hlarge) (hole_collision_card P H R hcover hunique)

/-- Each cell smaller by one requires one distinct missing matching
slot in a larger cell. The sum of these slots is charged to holes. -/
theorem hole_collision_matching_deficit {ι : Type*} (J : Finset ι)
    (e : ι → ℤ) (g h : ℤ)
    (hsmall : ∀ j ∈ J, e j ≤ g - 1)
    (hcap : ∑ j ∈ J, (g - e j) ≤ h) :
    (J.card : ℤ) ≤ h := by
  have hle : ∑ j ∈ J, (1 : ℤ) ≤ ∑ j ∈ J, (g - e j) := by
    apply Finset.sum_le_sum
    intro j hj
    have hj' := hsmall j hj
    omega
  simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using hle.trans hcap

/-- Exact order after the hole collision excludes all internal core
edges and ordinary multi rows and forces the internal pole to be full. -/
theorem hole_collision_pole_order (t g h N : ℤ)
    (hcount : N = t * (g + 1) + h - (t - 1)) :
    N = t * g + 1 + h := by nlinarith

end Erdos552

#print axioms Erdos552.hole_collision_card
#print axioms Erdos552.hole_collision_local_cap
#print axioms Erdos552.hole_collision_matching_deficit
#print axioms Erdos552.hole_collision_pole_order
