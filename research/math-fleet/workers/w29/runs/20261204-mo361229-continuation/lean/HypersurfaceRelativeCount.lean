namespace ProfiniteDomain.PointBounds

open scoped Classical
noncomputable section

/-- The actual point count of a monic hypersurface, from good scaled-line curve estimates.
The exceptional polynomial uses the Bertini parameter order (c,b,a). -/
theorem monic_hypersurface_relative_error_of_scaled_lines
    {k F : Type*} [Field k] [Field F] [Fintype F] [Algebra k F] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0)
    (C : ℝ) (hC : 0 ≤ C)
    (hgood : ∀ (c : Fin n → Fˣ) (a b : Fin n → F),
      MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector (c, a, b)) B ≠ 0 →
      |(Nat.card {z : F × F //
          P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F)
            (scaledLineCoordinates c a b z.1)) z.2 = 0} : ℝ) - Nat.card F| ≤
        C * Real.sqrt (Nat.card F)) :
    |(Nat.card {z : (Fin (n + 1) → F) × F //
        P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) z.1) z.2 = 0} : ℝ) /
          (Nat.card F : ℝ) ^ (n + 1) - 1| ≤
      C / Real.sqrt (Nat.card F) +
        (P.natDegree + 1 : ℕ) * (∑ i, (B.degreeOf i : ℝ)) /
          ((Nat.card F : ℝ) - 1) := by
  let Z (z : (Fin (n + 1) → F) × F) : Prop :=
    P.eval₂ (MvPolynomial.eval₂Hom (algebraMap k F) z.1) z.2 = 0
  let q : ℝ := Nat.card F
  let u : ℝ := Nat.card Fˣ
  let A : ℝ := q ^ n
  let L : ℝ := u ^ n * q ^ n
  let N : ℝ := Nat.card {z : (Fin (n + 1) → F) × F // Z z}
  let Nv (v : ScaledLineParameters F n) : ℝ :=
    Nat.card {z : F × F // Z (scaledLineCoordinates v.1 v.2.1 v.2.2 z.1, z.2)}
  let bad : Finset (ScaledLineParameters F n) :=
    Finset.univ.filter fun v =>
      MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B = 0
  let d : ℝ := (P.natDegree + 1 : ℕ)
  let bdeg : ℝ := ∑ i, (B.degreeOf i : ℝ)
  have hq : 0 < q := by
    dsimp [q]
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
  have hu : 0 < u := by
    dsimp [u]
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Fˣ)
  have hA : 0 < A := pow_pos hq _
  have hL : 0 < L := mul_pos (pow_pos hu _) (pow_pos hq _)
  have hd : 0 ≤ d := by dsimp [d]; positivity
  have hcard : (Fintype.card (ScaledLineParameters F n) : ℝ) = A * L := by
    rw [← Nat.card_eq_fintype_card]
    simp only [ScaledLineParameters, Nat.card_prod, Nat.card_fun, Nat.card_fin,
      Nat.cast_mul, Nat.cast_pow]
    dsimp [A, L, q, u]
    ring
  have hsum : (∑ v, Nv v) = N * L := by
    dsimp [Nv, N, L, u, q]
    exact_mod_cast sum_card_scaledLineFibers Z
  have hbad : (bad.card : ℝ) ≤ (bdeg / (q - 1)) * (A * L) := by
    rw [← hcard]
    apply (div_le_iff₀ (by rw [hcard]; exact mul_pos hA hL)).mp
    simpa only [bad, bdeg, q, Nat.card_eq_fintype_card] using
      scaledParameter_bad_fraction (F := F) B hB
  have good : ∀ v, v ∉ bad → |Nv v - q| ≤ C * Real.sqrt q := by
    intro v hv
    have hvB :
        MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector v) B ≠ 0 := by
      simpa only [bad, Finset.mem_filter, Finset.mem_univ, true_and] using hv
    simpa only [Nv, Z, q] using hgood v.1 v.2.1 v.2.2 hvB
  have all_lines (v : ScaledLineParameters F n) : |Nv v - q| ≤ d * q := by
    have hNv : 0 ≤ Nv v := by dsimp [Nv]; positivity
    have hupper : Nv v ≤ (P.natDegree : ℝ) * q := by
      dsimp [Nv, Z, q]
      exact_mod_cast card_monic_scaledLineFiber_le P hP v.1 v.2.1 v.2.2
    have hmq : 0 ≤ (P.natDegree : ℝ) * q :=
      mul_nonneg (Nat.cast_nonneg _) hq.le
    have hd' : d = (P.natDegree : ℝ) + 1 := by simp only [d, Nat.cast_add, Nat.cast_one]
    rw [hd']
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hbound := sum_error_le_good_bad bad Nv q (C * Real.sqrt q) (d * q)
    (mul_nonneg hC (Real.sqrt_nonneg q)) good (fun v _ => all_lines v)
  rw [hsum, hcard] at hbound
  have hsqrt : C / Real.sqrt q * q = C * Real.sqrt q := by
    calc
      _ = (C / Real.sqrt q) * (Real.sqrt q * Real.sqrt q) := by
        rw [Real.mul_self_sqrt hq.le]
      _ = _ := by
        rw [← mul_assoc, div_mul_cancel₀ C (Real.sqrt_pos.mpr hq).ne']
  have hfinal := relative_error_of_general_incidence N A L q (bad.card : ℝ)
    (C / Real.sqrt q) (bdeg / (q - 1)) d hA hL hq hd hbad
    (by simpa only [hsqrt] using hbound)
  simpa only [N, Z, A, q, d, bdeg, pow_succ, mul_div_assoc] using hfinal

end
end ProfiniteDomain.PointBounds
