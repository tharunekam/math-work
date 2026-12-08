import MixedDifferenceMVT
import DiscreteCurvatureTest

namespace Fleet687.ClassicalPairs
open Set Finset

/-- Apply the discrete second derivative test after any number of forward
differences. The lower curvature and upper slope are measured on the original
phase on the interval extended by the sum of all shifts. -/
theorem mixed_correlation_curvature (hs : List ℝ) (F : ℕ → ℝ → ℝ)
    {a b : ℕ} (ab : a ≤ b) (shiftpos : ∀ h ∈ hs, 0 < h)
    (cf : Continuous (F 0)) {M λ₀ : ℝ} (positive : 0 < λ₀)
    (chain : ∀ k x, x ∈ Icc (a : ℝ) (b + hs.sum) → HasDerivAt (F k) (F (k+1) x) x)
    (slope : ∀ x ∈ Icc (a : ℝ) (b + hs.sum), |hs.prod * F (1 + hs.length) x| ≤ M)
    (curvature : (∀ x ∈ Icc (a : ℝ) (b + hs.sum), λ₀ ≤ hs.prod * F (2 + hs.length) x) ∨
      (∀ x ∈ Icc (a : ℝ) (b + hs.sum), hs.prod * F (2 + hs.length) x ≤ -λ₀)) :
    ‖∑ n ∈ Finset.Icc a b, cisPhase (forwardDiff hs (F 0) n)‖ ≤
      17 + 18 * (2*M+5) / Real.sqrt λ₀ := by
  have inside {x y : ℝ} (hx : x ∈ Icc (a : ℝ) b) (hy : y ∈ Icc x (x+hs.sum)) :
      y ∈ Icc (a : ℝ) (b+hs.sum) := ⟨hx.1.trans hy.1, by linarith [hx.2,hy.2]⟩
  have derivative (k : ℕ) (x : ℝ) (hx : x ∈ Icc (a : ℝ) b) :
      HasDerivAt (forwardDiff hs (F k)) (forwardDiff hs (F (k+1)) x) x :=
    forwardDiff_hasDerivAt hs shiftpos (fun y hy ↦ chain k y (inside hx hy))
  have value (k : ℕ) (x : ℝ) (hx : x ∈ Icc (a : ℝ) b) :
      ∃ y ∈ Icc (a : ℝ) (b+hs.sum), forwardDiff hs (F k) x = hs.prod * F (k+hs.length) y := by
    obtain ⟨y, hy, eq⟩ := forwardDiff_mean_value hs (fun j ↦ F (k+j)) x shiftpos
      (fun j _ y hy ↦ by simpa only [Nat.add_assoc] using chain (k+j) y (inside hx hy))
    exact ⟨y, inside hx hy, by simpa only [Nat.add_zero] using eq⟩
  have allContinuous (L : List ℝ) : Continuous (forwardDiff L (F 0)) := by
    induction L with
    | nil => exact cf
    | cons h rest ih => exact (ih.comp (continuous_id.add continuous_const)).sub ih
  have signed : (∀ x ∈ Icc (a : ℝ) b, λ₀ ≤ forwardDiff hs (F 2) x) ∨
      (∀ x ∈ Icc (a : ℝ) b, forwardDiff hs (F 2) x ≤ -λ₀) := by
    rcases curvature with positiveSign | negativeSign
    · left
      intro x hx
      obtain ⟨y,hy,eq⟩ := value 2 x hx
      exact eq.symm ▸ positiveSign y hy
    · right
      intro x hx
      obtain ⟨y,hy,eq⟩ := value 2 x hx
      exact eq.symm ▸ negativeSign y hy
  apply discrete_curvature_test ab _ _ _ (allContinuous hs) positive (derivative 0) (derivative 1)
    (fun x hx ↦ (derivative 2 x hx).continuousAt.continuousWithinAt)
  · intro x hx
    obtain ⟨y,hy,eq⟩ := value 1 x hx
    simpa only [eq] using slope y hy
  · intro x hx
    rcases signed with h | h
    · exact (h x hx).trans (le_abs_self _)
    · exact (show λ₀ ≤ -forwardDiff hs (F 2) x by linarith [h x hx]).trans (neg_le_abs _)
  · exact signed.imp (fun h x hx ↦ positive.le.trans (h x hx))
      (fun h x hx ↦ (h x hx).trans (neg_nonpos.mpr positive.le))

#print axioms mixed_correlation_curvature
end Fleet687.ClassicalPairs
