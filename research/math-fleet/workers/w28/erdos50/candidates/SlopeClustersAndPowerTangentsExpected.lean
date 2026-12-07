import Mathlib

private def directionalIncrement (f : ℝ → ℝ) (center side length : ℝ) : ℝ :=
  (f (center + side*length) - f center) / (side*length)

def W28Expected : Prop :=
  (∀ (f : ℝ → ℝ) (center side : ℝ), Continuous f → side ≠ 0 →
    (∀ y > (0:ℝ), ∀ r > (0:ℝ), ∃ h, 0<h ∧ h<r ∧ directionalIncrement f center side h<y) →
    (∀ y > (0:ℝ), ∀ r > (0:ℝ), ∃ h, 0<h ∧ h<r ∧ y<directionalIncrement f center side h) →
    ∀ y > (0:ℝ), ∀ r > (0:ℝ), ∃ h, 0<h ∧ h<r ∧ directionalIncrement f center side h=y) ∧
  (∀ (f : ℝ → ℝ) (x d t : ℝ), 0<x → x<1 →
    HasDerivWithinAt f d (Set.Icc 0 1) x →
    HasDerivAt (fun z : ℝ => f (x*(z/x)^t)) (d*t) x)
