import W57CyclicSpacing

namespace W57.CyclicSpacing

/-- Given at least two orientations per unordered chord and D ≤ k, the circle
bounds the product of the integer count k and any determinant gap by π³. -/
theorem count_mul_gap_le (P : Finset ℂ) (k : ℕ) {D δ : ℝ} (hD : 0 < D)
    (hDk : D ≤ (k : ℝ)) (hcard : 2 * k ≤ P.card) (hsize : 3 ≤ P.card)
    (hnorm : ∀ z ∈ P, ‖z‖ = D)
    (hgap : ∀ x ∈ P, ∀ y ∈ P, ∀ z ∈ P, x ≠ y → x ≠ z → y ≠ z →
      δ ≤ |Circumcircle.det (y - x) (z - x)|) :
    δ * (k : ℝ) ≤ Real.pi ^ 3 := by
  obtain ⟨x,hx,y,hy,z,hz,hxy,hxz,hyz,hlen⟩ := exists_short_chords P hD.le hsize hnorm
  let S := dist x y + dist y z
  have hS : 0 ≤ S := add_nonneg dist_nonneg dist_nonneg
  have hk : (0 : ℝ) < k := hD.trans_le hDk
  have hcard' : 2 * (k : ℝ) ≤ (P.card : ℝ) := by exact_mod_cast hcard
  change (P.card : ℝ) * S ≤ _ at hlen
  have hks : (k : ℝ) * S ≤ 2 * Real.pi * D := by
    have hb := mul_le_mul_of_nonneg_right hcard' hS
    nlinarith only [hb, hlen]
  have hSbound : S ≤ 2 * Real.pi := by
    by_contra! h
    have hstrict := mul_lt_mul_of_pos_left h hk
    have hle := mul_le_mul_of_nonneg_left hDk (show 0 ≤ 2 * Real.pi by positivity)
    nlinarith only [hstrict, hks, hle]
  have hs2 := mul_le_mul hSbound hSbound hS (show 0 ≤ 2 * Real.pi by positivity)
  have hs3 : S ^ 3 / 4 ≤ Real.pi ^ 2 * S := by
    have hb := mul_le_mul_of_nonneg_right hs2 hS
    nlinarith only [hb]
  have hp := SharpBuckets.chord_product_le_of_sum (x := x) (y := y) (z := z)
    (show dist x y + dist y z ≤ S from le_rfl)
  have hid := Circumcircle.chord_product ((hnorm y hy).trans (hnorm x hx).symm)
    ((hnorm z hz).trans (hnorm x hx).symm)
  rw [hnorm x hx] at hid
  have ha := mul_le_mul_of_nonneg_left (hgap x hx y hy z hz hxy hxz hyz)
    (show 0 ≤ 2 * D by positivity)
  rw [hid] at ha
  have hkarea := mul_le_mul_of_nonneg_right ((ha.trans hp).trans hs3) hk.le
  have hkarc := mul_le_mul_of_nonneg_left hks (sq_nonneg Real.pi)
  by_contra! h
  have hstrict := mul_lt_mul_of_pos_left h (show 0 < 2 * D by positivity)
  nlinarith only [hstrict, hkarea, hkarc]

/-- The integer chord count rounds the strict estimate k < 36 down to 35. -/
theorem lattice_radius_le_35 (P : Finset ℂ) (k : ℕ) {D : ℝ} {o s t : ℂ}
    (hDk : D ≤ (k : ℝ)) (hcard : 2 * k ≤ P.card)
    (hnorm : ∀ z ∈ P, ‖z‖ = D)
    (hcoset : ∀ p ∈ (P : Set ℂ), ∃ a b : ℤ, p = o + (a : ℂ) * s + (b : ℂ) * t)
    (hcov : Real.sqrt 3 / 2 ≤ |Circumcircle.det s t|) : D ≤ 35 := by
  by_contra! hD
  have hk35 : (35 : ℝ) < k := hD.trans_le hDk
  have hk35n : 35 < k := by exact_mod_cast hk35
  have hk36 : (36 : ℝ) ≤ k := by exact_mod_cast (show 36 ≤ k by omega)
  have hsize : 3 ≤ P.card := by omega
  have hbound := count_mul_gap_le P k (show 0 < D by linarith) hDk hcard hsize hnorm (by
    intro x hx y hy z hz hxy hxz hyz
    have hn := Circumcircle.abs_det_pos ((hnorm y hy).trans (hnorm x hx).symm)
      ((hnorm z hz).trans (hnorm x hx).symm) hxy hyz hxz.symm
    exact Circumcircle.lattice_triangle_det_gap hcoset hx hy hz (abs_pos.mp hn))
  have hroot : (173 : ℝ) / 100 ≤ Real.sqrt 3 := by
    by_contra! h
    have hsq := mul_le_mul h.le h.le (Real.sqrt_nonneg _) (by norm_num : (0 : ℝ) ≤ 173 / 100)
    nlinarith only [hsq, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hpi : Real.pi ^ 3 ≤ (3.1416 : ℝ) ^ 3 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d4.le _
  have hlow := mul_le_mul (show (173 : ℝ) / 200 ≤ |Circumcircle.det s t| by linarith)
    hk36 (by norm_num : (0 : ℝ) ≤ 36) (abs_nonneg _)
  nlinarith only [hlow, hbound, hpi]

end W57.CyclicSpacing

#print axioms W57.CyclicSpacing.lattice_radius_le_35
