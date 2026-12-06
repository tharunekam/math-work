import Mathlib

namespace Fleet687.Bonferroni

/-- If each factor is bounded above and below, the error from replacing all
factors by their upper bounds is bounded by the sum of the individual gaps
times the remaining upper factors. The lower bounds may be negative. -/
theorem product_lower_of_factor_bounds {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (q upper lower : ι → ℝ) (nonneg : ∀ i, 0 ≤ q i)
    (le_upper : ∀ i, q i ≤ upper i) (lower_le : ∀ i, lower i ≤ q i) :
    (∏ j ∈ s, upper j) -
        (∑ j ∈ s, (upper j - lower j) * ∏ k ∈ s.erase j, upper k) ≤
      ∏ j ∈ s, q j := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    let u := ∏ j ∈ s, upper j
    let e := ∑ j ∈ s, (upper j - lower j) * ∏ k ∈ s.erase j, upper k
    have u_nonneg : 0 ≤ u :=
      Finset.prod_nonneg fun j _hj => (nonneg j).trans (le_upper j)
    have e_nonneg : 0 ≤ e := by
      apply Finset.sum_nonneg
      intro j _hj
      exact mul_nonneg (sub_nonneg.mpr ((lower_le j).trans (le_upper j)))
        (Finset.prod_nonneg fun k _hk => (nonneg k).trans (le_upper k))
    have remaining :
        (∑ j ∈ s, (upper j - lower j) * ∏ k ∈ (insert i s).erase j, upper k) =
          upper i * e := by
      dsimp only [e]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have different : i ≠ j := by
        intro eq
        subst j
        exact hi hj
      have absent : i ∉ s.erase j := fun member => hi (Finset.mem_erase.mp member).2
      rw [Finset.erase_insert_of_ne different, Finset.prod_insert absent]
      ring
    rw [Finset.sum_insert hi, Finset.erase_insert hi, remaining]
    simp only [Finset.prod_insert hi]
    change upper i * u - ((upper i - lower i) * u + upper i * e) ≤
      q i * (∏ j ∈ s, q j)
    calc
      _ = lower i * u - upper i * e := by ring
      _ ≤ q i * u - q i * e :=
        sub_le_sub (mul_le_mul_of_nonneg_right (lower_le i) u_nonneg)
          (mul_le_mul_of_nonneg_right (le_upper i) e_nonneg)
      _ = q i * (u - e) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (nonneg i)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.product_lower_of_factor_bounds
