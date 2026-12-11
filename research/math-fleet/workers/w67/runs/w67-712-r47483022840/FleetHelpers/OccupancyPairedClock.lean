import FleetHelpers.OccupancyIntervalAssociation

open scoped BigOperators

namespace FleetHelpers.OccupancyPairedClock

open FleetHelpers.OccupancySharedClock
open FleetHelpers.OccupancyIntervalAssociation

/-- The second moment dominates the square of the first, even without
monotonicity of the underlying sample. -/
theorem mean_square_ge {ι : Type*} (s : Finset ι) (w f : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : (∑ i ∈ s, w i) = 1) :
    clockMean s w f * clockMean s w f ≤
      clockMean s w (fun x => f x * f x) := by
  have h := weighted_association s w f f hw (by
    intro i _ j _
    exact mul_self_nonneg (f i - f j))
  simpa only [hn, one_mul, clockMean, mul_assoc] using h

/-- Exact finite-sample second moment of one survival factor. -/
theorem square_moment_identity {ι : Type*} (s : Finset ι) (w h : ι → ℝ)
    (a : ℝ) (hn : (∑ i ∈ s, w i) = 1) :
    clockMean s w (fun x => (1 - a * h x)^2) =
      1 - 2 * a * clockMean s w h +
        a^2 * clockMean s w (fun x => (h x)^2) := by
  unfold clockMean
  calc
    _ = ∑ i ∈ s, (w i - (2 * a) * (w i * h i) +
          a^2 * (w i * (h i)^2)) := by
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, hn]

/-- Grouping two copies of an increasing factor as one square in
the family association theorem. -/
theorem paired_family_step {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (w f : ι → ℝ) (fs : List (ι → ℝ))
    (hw : ∀ i ∈ s, 0 ≤ w i) (hn : (∑ i ∈ s, w i) = 1)
    (hf : ∀ x, 0 ≤ f x) (hm : Monotone f)
    (hfs : ∀ g ∈ fs, ∀ x, 0 ≤ g x)
    (hms : ∀ g ∈ fs, Monotone g) :
    clockMean s w (fun x => f x * f x) * meanProduct s w fs ≤
      clockMean s w (fun x => f x * (f x * clockProduct fs x)) := by
  have hsq : Monotone (fun x => f x * f x) := by
    intro x y hxy
    exact mul_le_mul (hm hxy) (hm hxy) (hf x) (hf y)
  have hnon : ∀ g ∈ (fun x => f x * f x) :: fs, ∀ x, 0 ≤ g x := by
    intro g hg x
    rcases List.mem_cons.mp hg with heq | hmem
    · subst g
      exact mul_nonneg (hf x) (hf x)
    · exact hfs g hmem x
  have hmono : ∀ g ∈ (fun x => f x * f x) :: fs, Monotone g := by
    intro g hg
    rcases List.mem_cons.mp hg with heq | hmem
    · subst g
      exact hsq
    · exact hms g hmem
  have hh := family_association s w hw hn ((fun x => f x * f x) :: fs) hnon hmono
  simpa only [meanProduct, clockProduct, mul_assoc] using hh

/-- The repeated paired-moment lower bound weakly improves the
first-moment-only power bound. -/
theorem paired_power_ge (m s : ℝ) (n e : ℕ)
    (hm : 0 ≤ m) (h : m * m ≤ s) :
    m ^ (2 * n + e) ≤ s ^ n * m ^ e := by
  rw [pow_add, pow_mul]
  apply mul_le_mul_of_nonneg_right _ (pow_nonneg hm e)
  exact pow_le_pow_left₀ (sq_nonneg m) (by simpa only [pow_two] using h) n

/-- Division-free removal of the distinguished absent child factor. -/
theorem exclude_one_absence (z u : ℝ) (n : ℕ) :
    z * (z ^ n * u) = z ^ (n + 1) * u := by
  rw [pow_succ]
  ring

end FleetHelpers.OccupancyPairedClock
