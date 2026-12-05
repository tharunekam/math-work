import Mathlib

/-!
# Uniform distribution of a slot in an ordered coordinate frame

The same calculation applies to ordered triples of distinct cube directions
and to any other finite embedding sampled uniformly.
-/

open scoped BigOperators Classical

namespace MathFleet.W58.FrameSlot

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

private def relabelFiber (a : A) (i j : B) :
    {e : A ↪ B // e a = i} ≃ {e : A ↪ B // e a = j} :=
  (Equiv.embeddingCongr (Equiv.refl A) (Equiv.swap i j)).subtypeEquiv (fun e => by
    change e a = i ↔ Equiv.swap i j (e a) = j
    constructor
    · intro h
      rw [h, Equiv.swap_apply_left]
    · intro h
      apply (Equiv.swap i j).injective
      rw [Equiv.swap_apply_left]
      exact h)

theorem slot_sum (a : A) (i₀ : B) (f : B → ℝ) :
    (∑ e : A ↪ B, f (e a)) =
      (Fintype.card {e : A ↪ B // e a = i₀} : ℝ) * ∑ i : B, f i := by
  classical
  rw [← Fintype.sum_fiberwise' (fun e : A ↪ B => e a) f, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Fintype.card_congr (relabelFiber a i i₀)]

theorem uniform_slot (a : A) (i₀ : B) (f : B → ℝ) :
    (Fintype.card B : ℝ) * (∑ e : A ↪ B, f (e a)) =
      (Fintype.card (A ↪ B) : ℝ) * ∑ i : B, f i := by
  have h := slot_sum a i₀ (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  rw [slot_sum a i₀ f, h]
  ring

end MathFleet.W58.FrameSlot

#print axioms MathFleet.W58.FrameSlot.slot_sum
#print axioms MathFleet.W58.FrameSlot.uniform_slot
