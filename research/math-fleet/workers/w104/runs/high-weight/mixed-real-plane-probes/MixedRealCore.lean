import Mathlib

/-! Mixed real-plane saturation: abstract trace-normalization and conjugacy.
This does not establish the full finite-field census or H4. -/

namespace MathFleet.W104.MixedRealPlane

theorem normalized_cross_conjugate {K : Type*} [Field K]
    (σ : K →+* K) (f : K → K)
    (hf : ∀ a : K, σ (f a) = f (σ a))
    (x y : K) (hx : σ x = x) (hy : σ y = y + 1) :
    σ ((f x + f y) / f (x + y)) =
      (f x + f (y + 1)) / f (x + y + 1) := by
  calc
    σ ((f x + f y) / f (x + y)) =
        (σ (f x) + σ (f y)) / σ (f (x + y)) := by
      rw [map_div₀, map_add]
    _ = (f x + f (y + 1)) / f (x + y + 1) := by
      rw [hf x, hf y, hf (x + y), map_add, hx, hy, ← add_assoc]

theorem real_trace_seed_collision {K : Type*} [Field K]
    (σ : K →+* K) (f : K → K)
    (h2 : ∀ a : K, a + a = 0)
    (hf : ∀ a : K, σ (f a) = f (σ a))
    (hm : ∀ a b : K, f (a * b) = f a * f b)
    (x t : K) (ht : t ≠ 0) (hft : f t ≠ 0)
    (htr : σ x = x + t) (hfix : σ t = t)
    (hreal : σ (f x + f (x + 1)) = f x + f (x + 1)) :
    σ (x / t) = x / t + 1 ∧
    σ ((x + 1) / t) = (x + 1) / t + 1 ∧
    f (x / t) + f (x / t + 1) =
      f ((x + 1) / t) + f ((x + 1) / t + 1) := by
  have hv : σ (x / t) = x / t + 1 := by
    rw [map_div₀, htr, hfix, add_div, div_self ht]
  have hw : σ ((x + 1) / t) = (x + 1) / t + 1 := by
    rw [map_div₀, map_add, map_one, htr, hfix,
      show x + t + 1 = x + 1 + t by ac_rfl, add_div, div_self ht]
  have hdiv (a : K) : f (a / t) = f a / f t := by
    apply (eq_div_iff hft).2
    rw [← hm, div_mul_cancel₀ _ ht]
  have hn : σ (f (x / t) + f ((x + 1) / t)) =
      f (x / t) + f ((x + 1) / t) := by
    rw [hdiv x, hdiv (x + 1), ← add_div, map_div₀, hreal, hf t, hfix]
  have hs : f (x / t) + f ((x + 1) / t) =
      f (x / t + 1) + f ((x + 1) / t + 1) := by
    calc
      _ = σ (f (x / t) + f ((x + 1) / t)) := hn.symm
      _ = _ := by rw [map_add, hf (x / t), hf ((x + 1) / t), hv, hw]
  refine ⟨hv, hw, ?_⟩
  let a := f (x / t)
  let b := f (x / t + 1)
  let c := f ((x + 1) / t)
  let e := f ((x + 1) / t + 1)
  change a + c = b + e at hs
  change a + b = c + e
  calc
    a + b = (a + b) + (c + c) := by rw [h2 c, add_zero]
    _ = (a + c) + (b + c) := by ac_rfl
    _ = (b + e) + (b + c) := by rw [hs]
    _ = (b + b) + (c + e) := by ac_rfl
    _ = c + e := by rw [h2 b, zero_add]

end MathFleet.W104.MixedRealPlane

#print axioms MathFleet.W104.MixedRealPlane.normalized_cross_conjugate
#print axioms MathFleet.W104.MixedRealPlane.real_trace_seed_collision
