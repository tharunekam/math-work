import Mathlib

/-- Independent guard for the supremum over larger radii and the exact
    avoidance coefficient alpha inverse minus one. -/
def W28Expected : Prop :=
  (∀ (density : ℝ → ℝ) (radius base forcing factor : ℝ),
    0 < radius → 0 ≤ factor → factor < 1 →
    (∀ t : ℝ, radius ≤ t → density t ≤ base) →
    (∀ h : ℝ, 0 < h → h < radius →
      density h ≤ forcing + factor * sSup
        {v : ℝ | ∃ t : ℝ, 2*h ≤ t ∧ v = density t}) →
    ∀ h : ℝ, 0 < h → density h ≤ max base (forcing/(1-factor))) ∧
  (∀ α leftError windowError : ℝ, (1:ℝ)/2 < α →
    0 ≤ leftError → 0 ≤ windowError →
    (∀ ε : ℝ, 0 < ε → leftError ≤ (1/α-1)*leftError+ε) →
    (∀ ε : ℝ, 0 < ε → windowError ≤ (1/α-1)*leftError+ε) →
    leftError = 0 ∧ windowError = 0)
