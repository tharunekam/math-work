import RankinLower

/-!
# Rankin's classical lower scale for the registered primorial covering height

This file puts the shifted logarithms and integer division from the finite cover into
the standard unshifted formula. Rankin established this scale in 1938. Ford, Green,
Konyagin, Maynard and Tao later removed one factor of log-log from the denominator.
-/

namespace W388RankinOrder

open Filter LongGapsBetweenPrimes

/-- The classical Rankin lower scale, using natural logarithms. -/
noncomputable def rankinScale (x : ℝ) : ℝ :=
  x * Real.log x * Real.log (Real.log (Real.log x)) / Real.log (Real.log x) ^ 2

/-- Shrinking the sieve cutoff by four and dividing its length by the logarithm
costs at most the displayed absolute factor at large cutoffs. -/
theorem compare_scales :
    ∀ᶠ x : ℝ in atTop, rankinScale x ≤ 32 * (coverScale (x / 4) / Real.log x) := by
  have log1 := Real.tendsto_log_atTop
  have log2 : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop := log1.comp log1
  have log3 : Tendsto (fun x : ℝ => Real.log (Real.log (Real.log x))) atTop atTop :=
    log1.comp log2
  filter_upwards [eventually_ge_atTop (8 : ℝ),
    log1.eventually_ge_atTop (max 2 (2 * Real.log 4)),
    log2.eventually_ge_atTop (max 2 (2 * Real.log 2)),
    log3.eventually_ge_atTop (max 2 (2 * Real.log 2))]
    with x hx bound1 bound2 bound3
  let L := Real.log x
  let M := Real.log L
  let N := Real.log M
  let A := Real.log (x / 4)
  let B := Real.log A
  let C := Real.log B
  have hL : 2 ≤ L ∧ 2 * Real.log 4 ≤ L := max_le_iff.mp bound1
  have hM : 2 ≤ M ∧ 2 * Real.log 2 ≤ M := max_le_iff.mp bound2
  have hN : 2 ≤ N ∧ 2 * Real.log 2 ≤ N := max_le_iff.mp bound3
  have xPos : 0 < x := by linarith
  have lPos : 0 < L := by linarith [hL.1]
  have mPos : 0 < M := by linarith [hM.1]
  have nPos : 0 < N := by linarith [hN.1]
  have aLow : L / 2 ≤ A := by
    change L / 2 ≤ Real.log (x / 4)
    rw [Real.log_div xPos.ne' (by norm_num)]
    change L / 2 ≤ L - Real.log 4
    linarith [hL.2]
  have aPos : 0 < A := lt_of_lt_of_le (by positivity : 0 < L / 2) aLow
  have bLow : M / 2 ≤ B := by
    calc M / 2 ≤ M - Real.log 2 := by linarith [hM.2]
      _ = Real.log (L / 2) := (Real.log_div lPos.ne' (by norm_num)).symm
      _ ≤ Real.log A := Real.log_le_log (by positivity) aLow
  have bPos : 0 < B := lt_of_lt_of_le (by positivity : 0 < M / 2) bLow
  have cLow : N / 2 ≤ C := by
    calc N / 2 ≤ N - Real.log 2 := by linarith [hN.2]
      _ = Real.log (M / 2) := (Real.log_div mPos.ne' (by norm_num)).symm
      _ ≤ Real.log B := Real.log_le_log (by positivity) bLow
  have cPos : 0 < C := lt_of_lt_of_le (by positivity : 0 < N / 2) cLow
  have aHigh : A ≤ L := Real.log_le_log (by positivity) (by linarith)
  have bHigh : B ≤ M := Real.log_le_log aPos aHigh
  have num : (x / 4) * (L / 2)^2 * (N / 2) ≤ (x / 4) * A^2 * C := by gcongr
  have den : B^2 * L ≤ M^2 * L := by gcongr
  have cmp : ((x / 4) * (L / 2)^2 * (N / 2)) / (M^2 * L) ≤
      ((x / 4) * A^2 * C) / (B^2 * L) := by
    apply (div_le_div_of_nonneg_right num (by positivity : 0 ≤ M^2 * L)).trans
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) den
  calc rankinScale x = 32 * (((x / 4) * (L / 2)^2 * (N / 2)) / (M^2 * L)) := by
        change x * L * N / M^2 = _
        field_simp [lPos.ne', mPos.ne'] <;> ring
    _ ≤ 32 * (((x / 4) * A^2 * C) / (B^2 * L)) := mul_le_mul_of_nonneg_left cmp (by norm_num)
    _ = 32 * (coverScale (x / 4) / Real.log x) := by
        change 32 * (((x / 4) * A^2 * C) / (B^2 * L)) =
          32 * (((x / 4) * A^2 * C / B^2) / L)
        ring

private theorem one_le_Y {n : ℕ} (hn : 2 ≤ n) : 1 ≤ Erdos687.Y n := by
  change 1 ≤ sSup {h : ℕ | Green46.IsCoveredByResidues n h}
  refine le_csSup ⟨primorial n, fun _ hy => (Erdos687.lt_primorial_of_isCoveredByResidues hy).le⟩ ?_
  refine ⟨fun _ => 1, ?_⟩
  intro m hm
  have mm := Finset.mem_Icc.mp hm
  have eq : m = 1 := by omega
  subst m
  exact ⟨2, hn, Nat.prime_two, Nat.ModEq.rfl⟩

/-- Positive constant and eventual bound along every natural cutoff for the genuine `Y`. -/
theorem canonical_rankin_lower :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, c * rankinScale n ≤ (Erdos687.Y n : ℝ) := by
  refine ⟨coverEta / 256, div_pos coverEta_pos (by norm_num), ?_⟩
  filter_upwards [compare_scales.natCast_atTop, W388RankinLower.eventually_real_lower.natCast_atTop,
    eventually_ge_atTop (2 : ℕ)] with n scale lower hn
  rw [Nat.floor_natCast] at lower
  have yOne : (1 : ℝ) ≤ Erdos687.Y n := by exact_mod_cast one_le_Y hn
  let R := coverScale ((n : ℝ) / 4) / Real.log n
  calc (coverEta / 256) * rankinScale n ≤ (coverEta / 256) * (32 * R) :=
        mul_le_mul_of_nonneg_left scale (div_nonneg coverEta_pos.le (by norm_num))
    _ = ((coverEta / 4) * R) / 2 := by ring
    _ ≤ ((Erdos687.Y n : ℝ) + 1) / 2 := div_le_div_of_nonneg_right lower (by norm_num)
    _ ≤ (Erdos687.Y n : ℝ) := by linarith

#print axioms compare_scales
#print axioms canonical_rankin_lower

end W388RankinOrder
