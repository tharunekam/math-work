import W57DenominatorMatchingTwelve

open Set Metric EuclideanGeometry
open scoped Classical

namespace W57.NearUnitQuantization

/-- Express the radical separation threshold by its sharp rational cutoff. -/
theorem radical_cutoff_of_fraction {q : ℕ} {D : ℝ}
    (hq : 0 < q) (hD : 0 < D)
    (hcut : (q:ℝ) < D^2/(16*D+64)) :
    8*((q:ℝ)+Real.sqrt ((q:ℝ)^2+q)) < D := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  have hd : 0 < 16*D+64 := by positivity
  have hpoly := (lt_div_iff₀ hd).mp hcut
  have hlin : 8*(q:ℝ) < D := by
    by_contra! hn
    have hm := mul_le_mul_of_nonneg_right hn hD.le
    nlinarith only [hm,hpoly,hp,mul_nonneg hp.le hD.le]
  have hroot := Real.sq_sqrt (show (0:ℝ) ≤ (q:ℝ)^2+q by positivity)
  have hsqr : (8*Real.sqrt ((q:ℝ)^2+q))^2 < (D-8*(q:ℝ))^2 := by
    nlinarith only [hroot,hpoly]
  have hlow := (sq_lt_sq₀
    (show 0 ≤ 8*Real.sqrt ((q:ℝ)^2+q) by positivity)
    (sub_nonneg.mpr hlin.le)).mp hsqr
  linarith only [hlow]

/-- Varying denominators are allowed independently on every original short pair
outside a six-site defect cover. No shared rational denominator is required. -/
theorem exact_optimizer_of_variable_denominators_six {n : ℕ} {A : Finset ℝ²}
    (hn : 23801 ≤ n) (hcard : A.card=n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card=n ∧ Erdos99.HasMinDist1 B} A)
    (B : Finset ℝ²) (hbad : 6*B.card ≤ n)
    (hnum : ∀ x∈A, ∀ y∈A, x≠y → x∉B → y∉B →
      dist x y ≤ 1+8/diam (A : Set ℝ²) →
      ∃ q : ℕ, 0 < q ∧
        (q:ℝ) < (diam (A : Set ℝ²))^2/(16*diam (A : Set ℝ²)+64) ∧
        ∃ k : ℤ, (q:ℝ)*(dist x y)^2=(k:ℝ)) :
    ∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1 := by
  apply W57.DefectCoverOptimizer.optimizer_exact_of_short_unit_off_cover
    hn hcard hA hmin B hbad
  intro x hx y hy hxy hxB hyB hshort
  obtain ⟨q,hq,hcut,k,hk⟩ := hnum x hx y hy hxy hxB hyB hshort
  have hD : 0 < diam (A : Set ℝ²) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 160)
      (W57.NearUnitTriangles.diameter_ge_160_of_card hn hcard hA)
  exact short_side_eq_one hq (radical_cutoff_of_fraction hq hD hcut)
    (hA.1 x hx y hy hxy) hshort ⟨k,hk⟩

/-- The accepted twelve-matching theorem in the rational cutoff form. -/
theorem nonunit_matching_of_optimizer_twelve_fraction {n : ℕ} {A : Finset ℝ²}
    (hn : 23801 ≤ n) (hcard : A.card=n) (hA : Erdos99.HasMinDist1 A)
    (hmin : IsMinOn (fun B : Finset ℝ² => diam (B : Set ℝ²))
      {B : Finset ℝ² | B.card=n ∧ Erdos99.HasMinDist1 B} A)
    (hnot : ¬ ∃ p∈A, ∃ q∈A, ∃ r∈A, dist p q=1 ∧ dist q r=1 ∧ dist p r=1) :
    ∃ M : List (Finset ℝ²), M.Pairwise Disjoint ∧ n < 12*M.length ∧
      ∀ U∈M, ∃ x∈A, ∃ y∈A, x≠y ∧ U={x,y} ∧
        1 < dist x y ∧ dist x y ≤ 1+8/diam (A : Set ℝ²) ∧
        ∀ q : ℕ, 0 < q →
          (q:ℝ) < (diam (A : Set ℝ²))^2/(16*diam (A : Set ℝ²)+64) →
          ∀ k : ℤ, (q:ℝ)*(dist x y)^2 ≠ (k:ℝ) := by
  obtain ⟨M,hpair,hlen,hM⟩ :=
    W57.DefectCoverOptimizer.nonunit_matching_of_optimizer_twelve hn hcard hA hmin hnot
  have hD : 0 < diam (A : Set ℝ²) :=
    lt_of_lt_of_le (by norm_num : (0:ℝ) < 160)
      (W57.NearUnitTriangles.diameter_ge_160_of_card hn hcard hA)
  refine ⟨M,hpair,hlen,?_⟩
  intro U hU
  obtain ⟨x,hx,y,hy,hxy,hU',hlo,hhi,hex⟩ := hM U hU
  refine ⟨x,hx,y,hy,hxy,hU',hlo,hhi,?_⟩
  intro q hq hcut k
  exact hex q hq (radical_cutoff_of_fraction hq hD hcut) k

#print axioms exact_optimizer_of_variable_denominators_six
#print axioms nonunit_matching_of_optimizer_twelve_fraction

end W57.NearUnitQuantization
