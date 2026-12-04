import W34EnergyNormalize
import W34R4Sharp

/-! # A common interval bound for arbitrary families of four-tuple residuals -/

open scoped BigOperators

namespace W34ResidualInterval

open W34Signed W34Difference W34R4Interval W34R4Difference

noncomputable def kernel (m H : ℝ) (d : ℤ) : ℝ :=
  4*m*H/(2*H+|(d:ℝ)|)

theorem r4_le_kernel {A : Finset ℕ} (hB3 : IsB3 A) {d : ℤ}
    (hd : d ∉ differenceSet A) (L U : ℝ) (hLU : L<U)
    (hpos : ∀ x ∈ A, L ≤ (x:ℝ) ∧ (x:ℝ) ≤ U) :
    (r4 A d : ℝ) ≤ kernel (A.card:ℝ) (U-L) d := by
  have hden : 0 < 2*(U-L)+|(d:ℝ)| := by linarith [abs_nonneg (d:ℝ)]
  apply (le_div_iff₀ hden).mpr
  exact (mul_comm _ _).trans_le (r4_interval_bound hB3 hd L U hpos)

theorem r4_nonzero_le_four_card {A : Finset ℕ} (hB3 : IsB3 A) {d : ℤ}
    (hd : d ≠ 0) : r4 A d ≤ 4*A.card := by
  by_cases hD : d ∈ differenceSet A
  · rw [r4_of_mem_difference hB3 hD hd]
    omega
  · have h := W34R4Sharp.r4_le_twice_card_sub_two hB3 hD
    omega

theorem weighted_r4_family {A : Finset ℕ} (hB3 : IsB3 A)
    (L U : ℝ) (hLU : L<U) (hpos : ∀ x ∈ A, L ≤ (x:ℝ) ∧ (x:ℝ) ≤ U)
    {ι : Type*} (P : Finset ι) (f : ι → ℤ) :
    (∑ p ∈ P, (r4 A (f p):ℝ)) ≤
      (∑ p ∈ P, kernel (A.card:ℝ) (U-L) (f p)) +
        4*(A.card:ℝ)*((P.filter (fun p => f p ∈ differenceSet A)).card:ℝ) +
        2*(A.card:ℝ)^2*((P.filter (fun p => f p=0)).card:ℝ) := by
  classical
  let K := fun p => kernel (A.card:ℝ) (U-L) (f p)
  have hH : 0 < U-L := sub_pos.mpr hLU
  have hm : 0 ≤ (A.card:ℝ) := by positivity
  have hK (p : ι) : 0 ≤ K p := by
    dsimp only [K, kernel]
    positivity
  have hDsum :
      (∑ p ∈ P, if f p ∈ differenceSet A then 4*(A.card:ℝ) else 0) =
        4*(A.card:ℝ)*((P.filter (fun p => f p ∈ differenceSet A)).card:ℝ) := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul, mul_comm]
  have hZsum :
      (∑ p ∈ P, if f p=0 then 2*(A.card:ℝ)^2 else 0) =
        2*(A.card:ℝ)^2*((P.filter (fun p => f p=0)).card:ℝ) := by
    rw [← Finset.sum_filter]
    simp [nsmul_eq_mul, mul_comm]
  calc
    _ ≤ ∑ p ∈ P, (K p + (if f p ∈ differenceSet A then 4*(A.card:ℝ) else 0) +
          (if f p=0 then 2*(A.card:ℝ)^2 else 0)) := by
      apply Finset.sum_le_sum
      intro p _
      by_cases hz : f p=0
      · have hzero : (r4 A (f p):ℝ) ≤ 2*(A.card:ℝ)^2 := by
          rw [hz]
          exact_mod_cast (show r4 A 0 ≤ 2*A.card^2 by rw [r4_zero hB3]; omega)
        rw [if_pos hz]
        split_ifs <;> linarith [hK p]
      · rw [if_neg hz]
        by_cases hd : f p ∈ differenceSet A
        · rw [if_pos hd]
          have hfour : (r4 A (f p):ℝ) ≤ 4*(A.card:ℝ) := by
            exact_mod_cast r4_nonzero_le_four_card hB3 hz
          linarith [hK p]
        · simpa only [if_neg hd, add_zero] using r4_le_kernel hB3 hd L U hLU hpos
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hDsum, hZsum]

end W34ResidualInterval
