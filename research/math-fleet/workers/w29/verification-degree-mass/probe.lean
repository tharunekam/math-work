import OMAStatements.S_mo_361229

namespace ProfiniteDomain.DegreeMass

/-- Summation by a discrete degree is legitimate once the finite strata have a
summable nonnegative total. This records convergence before reindexing. -/
theorem sum_by_degree {ι : Type*} (degree : ι → ℕ)
    (finiteStratum : ∀ n, Finite {i : ι // degree i = n})
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (Nat.card {i : ι // degree i = n} : ℝ) * w n)) :
    Summable (fun i : ι => w (degree i)) ∧
      (∑' i : ι, w (degree i)) =
        ∑' n : ℕ, (Nat.card {i : ι // degree i = n} : ℝ) * w n := by
  classical
  letI (n : ℕ) : Finite {i : ι // degree i = n} := finiteStratum n
  have stratum (n : ℕ) :
      (∑' i : {i : ι // degree i = n}, w (degree i.1)) =
        (Nat.card {i : ι // degree i = n} : ℝ) * w n := by
    letI := Fintype.ofFinite {i : ι // degree i = n}
    simp only [show (fun i : {i : ι // degree i = n} => w (degree i.1)) =
      (fun _ => w n) from funext fun i => congrArg w i.2]
    simp [tsum_fintype, Nat.card_eq_fintype_card]
  have summable : Summable (fun i : ι => w (degree i)) := by
    apply (summable_partition (fun i => hw (degree i))
      (s := fun n => {i : ι | degree i = n}) ?_).2
    · refine ⟨?_, ?_⟩
      · intro n
        change Summable (fun i : {i : ι // degree i = n} => w (degree i.1))
        letI : Finite {i : ι // degree i = n} := finiteStratum n
        exact Summable.of_finite
      · change Summable (fun n : ℕ => ∑' i : {i : ι // degree i = n}, w (degree i.1))
        simpa only [stratum] using hs
    · intro i
      exact ⟨degree i, rfl, fun n hn => hn.symm⟩
  refine ⟨summable, ?_⟩
  calc
    _ = ∑' n : ℕ, ∑' i : {i : ι // degree i = n}, w (degree i.1) :=
      (summable.hasSum.tsum_fiberwise degree).tsum_eq.symm
    _ = _ := tsum_congr stratum

/-- Positive degrees split the actual point sum into degree one and the complete
higher-degree tail, without leaving a degree-zero term. -/
theorem split_degree_one {ι : Type*} (degree : ι → ℕ)
    (finiteStratum : ∀ n, Finite {i : ι // degree i = n})
    (positive : ∀ i, 0 < degree i)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (hs : Summable (fun n : ℕ => (Nat.card {i : ι // degree i = n} : ℝ) * w n)) :
    (∑' i : ι, w (degree i)) =
      (Nat.card {i : ι // degree i = 1} : ℝ) * w 1 +
        ∑' n : ℕ, (Nat.card {i : ι // degree i = n + 2} : ℝ) * w (n + 2) := by
  classical
  haveI : IsEmpty {i : ι // degree i = 0} :=
    ⟨fun i => (Nat.ne_of_gt (positive i.1)) i.2⟩
  letI := Fintype.ofFinite {i : ι // degree i = 0}
  have hzero : Nat.card {i : ι // degree i = 0} = 0 := by
    simp [Nat.card_eq_fintype_card]
  rw [(sum_by_degree degree finiteStratum w hw hs).2]
  have h := hs.sum_add_tsum_nat_add 2
  simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    zero_add, hzero, Nat.cast_zero, zero_mul] using h.symm

/-- A bounded sequence multiplying a geometric tail admits a uniform quadratic
bound when the ratio is at most one half. -/
theorem bounded_geometric_tail (x M : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1 / 2)
    (hM : 0 ≤ M) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) :
    Summable (fun n : ℕ => a n * x ^ (n + 2)) ∧
      0 ≤ (∑' n : ℕ, a n * x ^ (n + 2)) ∧
      (∑' n : ℕ, a n * x ^ (n + 2)) ≤ 2 * M * x ^ 2 := by
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hgeom : Summable (fun n : ℕ => x ^ (n + 2)) := by
    simpa only [pow_add] using (summable_geometric_of_norm_lt_one hnorm).mul_right (x ^ 2)
  have h0 (n : ℕ) : 0 ≤ a n * x ^ (n + 2) :=
    mul_nonneg (ha n).1 (pow_nonneg hx _)
  have hle (n : ℕ) : a n * x ^ (n + 2) ≤ M * x ^ (n + 2) :=
    mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx _)
  have hs := Summable.of_nonneg_of_le h0 hle (hgeom.mul_left M)
  have hinv : (1 - x)⁻¹ ≤ 2 :=
    (inv_le_iff_one_le_mul₀ (by linarith)).2 (by linarith)
  have htail : (∑' n : ℕ, x ^ (n + 2)) ≤ 2 * x ^ 2 := by
    calc
      _ = (1 - x)⁻¹ * x ^ 2 := by
        simp_rw [pow_add]
        rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hnorm]
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv (sq_nonneg x)
  refine ⟨hs, tsum_nonneg h0, ?_⟩
  calc
    _ ≤ ∑' n : ℕ, M * x ^ (n + 2) :=
      hs.tsum_le_tsum hle (hgeom.mul_left M)
    _ = M * ∑' n : ℕ, x ^ (n + 2) := tsum_mul_left
    _ ≤ M * (2 * x ^ 2) := mul_le_mul_of_nonneg_left htail hM
    _ = _ := by ring


/-- Normalized point-count coefficients with a square-root first-degree error
give a summable arithmetic fiber and the exact prime-norm error majorant. -/
theorem normalized_coefficients_error (q t C M : ℝ) (hq : 2 ≤ q) (ht : 0 < t)
    (hC : 0 ≤ C) (hM : 0 ≤ M) (a : ℕ → ℝ)
    (ha : ∀ n, 0 ≤ a n ∧ a n ≤ M) (ha0 : a 0 = 0)
    (ha1 : |a 1 - 1| ≤ C * q ^ (-(1 / 2 : ℝ))) :
    Summable (fun n : ℕ => a n * (q ^ (-(1 + t))) ^ n) ∧
      |(∑' n : ℕ, a n * (q ^ (-(1 + t))) ^ n) - q ^ (-(1 + t))| ≤
        C * q ^ (-(3 / 2 : ℝ)) + 2 * M * q ^ (-2 : ℝ) := by
  let x := q ^ (-(1 + t))
  have hqpos : 0 < q := by linarith
  have hx : 0 ≤ x := Real.rpow_nonneg hqpos.le _
  have hxinv : x ≤ q ^ (-1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  have hxhalf : x ≤ 1 / 2 := by
    calc
      _ ≤ q ^ (-1 : ℝ) := hxinv
      _ = q⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := (inv_le_iff_one_le_mul₀ hqpos).2 (by nlinarith)
  have hx2 : x ^ 2 ≤ q ^ (-2 : ℝ) := by
    change (q ^ (-(1 + t))) ^ 2 ≤ q ^ (-2 : ℝ)
    rw [← Real.rpow_mul_natCast hqpos.le (-(1 + t)) 2]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num; linarith)
  have hnorm : ‖x‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg hx]
    linarith
  have hs : Summable (fun n : ℕ => a n * x ^ n) :=
    Summable.of_nonneg_of_le
      (fun n => mul_nonneg (ha n).1 (pow_nonneg hx n))
      (fun n => mul_le_mul_of_nonneg_right (ha n).2 (pow_nonneg hx n))
      ((summable_geometric_of_norm_lt_one hnorm).mul_left M)
  obtain ⟨htail, htail0, htailBound⟩ :=
    bounded_geometric_tail x M hx hxhalf hM (fun n => a (n + 2)) (fun n => ha (n + 2))
  have hsum :
      (∑' n : ℕ, a n * x ^ n) =
        a 1 * x + ∑' n : ℕ, a (n + 2) * x ^ (n + 2) := by
    have h := hs.sum_add_tsum_nat_add 2
    simpa only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, ha0, zero_mul, pow_one] using h.symm
  have hfirst : |a 1 - 1| * x ≤ C * q ^ (-(3 / 2 : ℝ)) := by
    calc
      _ ≤ (C * q ^ (-(1 / 2 : ℝ))) * x :=
        mul_le_mul_of_nonneg_right ha1 hx
      _ ≤ (C * q ^ (-(1 / 2 : ℝ))) * q ^ (-1 : ℝ) :=
        mul_le_mul_of_nonneg_left hxinv
          (mul_nonneg hC (Real.rpow_nonneg hqpos.le _))
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add hqpos]
        norm_num
  have htailBound' :
      (∑' n : ℕ, a (n + 2) * x ^ (n + 2)) ≤ 2 * M * q ^ (-2 : ℝ) :=
    htailBound.trans (mul_le_mul_of_nonneg_left hx2 (mul_nonneg (by norm_num) hM))
  refine ⟨hs, ?_⟩
  change |(∑' n : ℕ, a n * x ^ n) - x| ≤ _
  rw [hsum]
  calc
    _ = |(a 1 - 1) * x + ∑' n : ℕ, a (n + 2) * x ^ (n + 2)| := by
      congr 1
      ring
    _ ≤ |(a 1 - 1) * x| + |∑' n : ℕ, a (n + 2) * x ^ (n + 2)| :=
      abs_add_le _ _
    _ = |a 1 - 1| * x + ∑' n : ℕ, a (n + 2) * x ^ (n + 2) := by
      rw [abs_mul, abs_of_nonneg hx, abs_of_nonneg htail0]
    _ ≤ _ := add_le_add hfirst htailBound'

end ProfiniteDomain.DegreeMass

#print axioms ProfiniteDomain.DegreeMass.sum_by_degree
#print axioms ProfiniteDomain.DegreeMass.split_degree_one
#print axioms ProfiniteDomain.DegreeMass.bounded_geometric_tail
#print axioms ProfiniteDomain.DegreeMass.normalized_coefficients_error
