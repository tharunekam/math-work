import W390AllOrders
import W390ExplicitApproximation
import W390QuantitativeRemoval

namespace W390ExplicitRemoval

/-- The smaller of the approximation and balanced-repair tolerances. -/
noncomputable def density (η : ℝ) : ℝ :=
  let p := W390ExplicitApproximation.parameters (η / 32)
  min p.density (W390BalancedParameters.balancedDensity p.labels η)

/-- The host size needed by both the approximation and the balanced repair. -/
noncomputable def threshold (η : ℝ) : ℕ :=
  let p := W390ExplicitApproximation.parameters (η / 32)
  max p.threshold (max (2 * W390BalancedParameters.blockDenominator p.labels η) 6)

/-- The closed tolerance and host-size formulas give the registered repair. -/
theorem from_threshold (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    0 < density η ∧ ∀ n, threshold η ≤ n → W390Canonical.RepairAt η (density η) n := by
  let p := W390ExplicitApproximation.parameters (η / 32)
  obtain ⟨hδ, approx⟩ := W390ExplicitApproximation.valid (ε := η / 32)
    (by positivity) (by linarith only [hη1])
  exact W390QuantitativeRemoval.removal_with_explicit_parameters
    p.labels p.threshold p.density η hδ hη approx

/-- A second explicit cap makes the same repair statement valid at all orders. -/
noncomputable def allOrdersDensity (η : ℝ) : ℝ :=
  min (density η) (1 / ((threshold η : ℝ)^4 + 1))

theorem all_orders (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) :
    0 < allOrdersDensity η ∧ ∀ n, W390Canonical.RepairAt η (allOrdersDensity η) n := by
  obtain ⟨hδ, repair⟩ := from_threshold η hη hη1
  exact W390Canonical.repair_all_orders_of_threshold η (density η) (threshold η) hη.le hδ repair

/-- Clipping the tolerance at one gives an explicit positive density at every
positive tolerance and every finite order. -/
theorem all_positive_tolerances (η : ℝ) (hη : 0 < η) :
    0 < allOrdersDensity (min η 1) ∧
      ∀ n, W390Canonical.RepairAt η (allOrdersDensity (min η 1)) n := by
  obtain ⟨hδ, repair⟩ := all_orders (min η 1) (lt_min hη zero_lt_one) (min_le_right _ _)
  refine ⟨hδ, ?_⟩
  intro n G hG hfree hbad
  obtain ⟨H, hH, hf, hs, hedit⟩ := repair n G hG hfree hbad
  exact ⟨H, hH, hf, hs,
    hedit.trans (mul_le_mul_of_nonneg_right (min_le_left η 1) (Nat.cast_nonneg (n.choose 3)))⟩

end W390ExplicitRemoval
