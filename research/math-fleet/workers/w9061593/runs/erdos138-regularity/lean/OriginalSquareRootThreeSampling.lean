import OriginalProductSamplingMeasure

open MeasureTheory ProbabilityTheory Real Finset
open scoped BigOperators

namespace E138Regularity.GowersIndicatorTransfer

def sampledBit (b : Bool) : ℝ := if b then 1 else 0

theorem sign_twice_bit (b : Bool) : measuredSign b = 2*sampledBit b-1 := by
  cases b <;> norm_num [measuredSign,sampledBit]

/-- Exact sqrt(3 |Q| L) threshold at each original indicator test under the actual product
measure. The factor two from signs cancels before applying the Gaussian exponent. -/
theorem actual_square_root_three_indicator_tail {X : Type*} [Fintype X] [DecidableEq X]
    (F : X → ℝ) (bounded : ∀ i, |F i| ≤ 1) (Q : Finset X) (nonempty : Q.Nonempty)
    (L : ℝ) (hL : 0 ≤ L) :
    (physicalSamplingMeasure F bounded).real
      {z | √(3*(Q.card:ℝ)*L) ≤ |∑ i ∈ Q, (sampledBit (z i)-(F i+1)/2)|} ≤
      2 * Real.exp (-6*L) := by
  let μ := physicalSamplingMeasure F bounded
  have hQ : (0:ℝ) < Q.card := by exact_mod_cast Finset.card_pos.mpr nonempty
  have signs (b : Bool) : measuredSign b ∈ Set.Icc (-1:ℝ) 1 := by
    cases b <;> norm_num [measuredSign]
  have twice (z : X → Bool) :
      ∑ i ∈ Q, (measuredSign (z i) - F i) = 2*∑ i ∈ Q, (sampledBit (z i)-(F i+1)/2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [sign_twice_bit]
    ring
  have root := Real.sq_sqrt (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hQ.le) hL)
  have exponent : -(2 * √(3*(Q.card:ℝ)*L))^2 / (2*Q.card) = -6*L := by
    apply (div_eq_iff (by positivity)).2
    nlinarith only [root]
  have h := genuine_finite_site_tail μ (fun i z => measuredSign (z i)) (actual_site_independence F bounded)
    (fun _ => (measurable_of_finite _).aemeasurable)
    (fun i => Filter.Eventually.of_forall (fun z => signs (z i)))
    Q (t := 2 * √(3*(Q.card:ℝ)*L)) (by positivity)
  simp only [μ,actual_site_mean,exponent] at h
  apply (measureReal_mono (μ := physicalSamplingMeasure F bounded) ?_).trans h
  intro z good
  change √(3*(Q.card:ℝ)*L) ≤ |∑ i ∈ Q, (sampledBit (z i)-(F i+1)/2)| at good
  change 2 * √(3*(Q.card:ℝ)*L) ≤ |∑ i ∈ Q, (measuredSign (z i)-F i)|
  rw [twice, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [good]

/-- Every atom of positive mass retains each prescribed original color exactly. This
includes prescribed red and blue sites and requires no separate union estimate. -/
theorem original_color_at_positive_atom {X : Type*} [Fintype X] [DecidableEq X]
    (F : X → ℝ) (bounded : ∀ i, |F i| ≤ 1) (z : X → Bool)
    (positive : 0 < (physicalSamplingMeasure F bounded).real {z}) (i : X) (b : Bool)
    (prescribed : F i = measuredSign b) : z i = b := by
  by_contra wrong
  have impossible (c d : Bool) (ne : c ≠ d) : siteWeight (measuredSign d) c = 0 := by
    cases c <;> cases d <;> norm_num [siteWeight,measuredSign] at *
  have zero : siteWeight (F i) (z i) = 0 := by rw [prescribed]; exact impossible _ _ wrong
  rw [physical_sampling_atom, Finset.prod_eq_zero (Finset.mem_univ i) zero] at positive
  exact (lt_irrefl 0) positive

end E138Regularity.GowersIndicatorTransfer
