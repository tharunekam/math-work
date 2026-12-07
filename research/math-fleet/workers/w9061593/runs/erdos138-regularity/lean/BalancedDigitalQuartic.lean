import CubicInverseCore

namespace E138Regularity.Higher

private theorem bounded_real_list_product (xs : List ℝ) (bounded : ∀ x ∈ xs, |x| ≤ 1) :
    |xs.prod| ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx : |x| ≤ 1 := bounded x (by simp)
      have rest : |xs.prod| ≤ 1 := ih (fun y hy => bounded y (by simp [hy]))
      rw [List.prod_cons, abs_mul]
      simpa only [one_mul] using mul_le_mul hx rest (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)

/-- Changing each clipped real cube factor by at most eps changes the
product by at most the number of factors times eps. -/
theorem empirical_centering_product_error (xs : List (ℝ × ℝ)) (eps : ℝ) (he : 0 ≤ eps)
    (bounds : ∀ u ∈ xs, |u.1| ≤ 1 ∧ |u.2| ≤ 1 ∧ |u.1 - u.2| ≤ eps) :
    |(xs.map Prod.fst).prod - (xs.map Prod.snd).prod| ≤ (xs.length : ℝ) * eps := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      obtain ⟨hx, _, hd⟩ := bounds x (by simp)
      have tail := ih (fun u hu => bounds u (by simp [hu]))
      have second : |(xs.map Prod.snd).prod| ≤ 1 := by
        apply bounded_real_list_product
        intro y hy
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hy
        exact (bounds u (by simp [hu])).2.1
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ]
      have factor : x.1 * (xs.map Prod.fst).prod - x.2 * (xs.map Prod.snd).prod =
          x.1 * ((xs.map Prod.fst).prod - (xs.map Prod.snd).prod) +
            (x.1 - x.2) * (xs.map Prod.snd).prod := by ring
      rw [factor]
      calc
        _ ≤ |x.1 * ((xs.map Prod.fst).prod - (xs.map Prod.snd).prod)| +
              |(x.1 - x.2) * (xs.map Prod.snd).prod| := abs_add_le _ _
        _ ≤ 1 * ((xs.length : ℝ) * eps) + eps * 1 := by
          rw [abs_mul, abs_mul]
          exact add_le_add (mul_le_mul hx tail (abs_nonneg _) (by norm_num))
            (mul_le_mul hd second (abs_nonneg _) he)
        _ = _ := by ring

/-- Once averaging the physical quadratic twists isolates the two cube
parities, a lower bound at the selected frequency survives an upper bound
for the opposite frequency. -/
theorem paired_parity_signal {a b : ℂ} {lower upper : ℝ}
    (main : lower ≤ ‖a‖) (opposite : ‖b‖ ≤ upper) : lower - upper ≤ ‖a + b‖ := by
  have bound := norm_sub_le (a + b) b
  rw [add_sub_cancel_right] at bound
  linarith

end E138Regularity.Higher
