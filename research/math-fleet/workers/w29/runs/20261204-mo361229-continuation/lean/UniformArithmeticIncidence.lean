namespace ProfiniteDomain.PointBounds

open Polynomial
universe u

/-- The exceptional-locus error O(1/q) may be absorbed into the curve error
O(1/sqrt q) with a constant independent of the characteristic. -/
theorem sqrt_error_uniform {q C D : ℝ} (hq : 2 ≤ q) (hD : 0 ≤ D) :
    C / Real.sqrt q + D / (q - 1) ≤ (C + 2*D) * q ^ (-(1/2 : ℝ)) := by
  have hq0 : 0 < q := by linarith
  have hsq : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsqle : Real.sqrt q ≤ q := by
    nlinarith [Real.sq_sqrt hq0.le, Real.sqrt_nonneg q, sq_nonneg (Real.sqrt q - 1)]
  have hdiv : D / (q - 1) ≤ (2 * D) / Real.sqrt q := by
    apply (div_le_div_iff₀ (by linarith : 0 < q - 1) hsq).mpr
    have hm := mul_le_mul_of_nonneg_left (show Real.sqrt q ≤ 2*(q-1) by linarith) hD
    linarith [show (2*D)*(q-1) = D*(2*(q-1)) by ring]
  rw [Real.rpow_neg hq0.le, ← Real.sqrt_eq_rpow, ← div_eq_mul_inv, add_div]
  exact add_le_add le_rfl hdiv

/-- One square-root bound covers every finite residue characteristic and every
monic polynomial family with the given degree and exceptional-locus bounds.
The bound is uniform even as the field and the polynomial vary together. -/
theorem uniform_monic_incidence_sqrt_error (d : ℕ) (H : ℝ) (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (F : Type u) [Field F] [Fintype F] (n : ℕ)
      (P : Polynomial (MvPolynomial (Fin (n + 1)) F)) (hP : P.Monic)
      (B : MvPolynomial (Fin n × Fin 3) F) (hB : B ≠ 0),
      ((P.natDegree + 1 : ℕ) : ℝ) * (∑ i, (B.degreeOf i : ℝ)) ≤ H →
      (∀ (c : Fin n → Fˣ) (a b : Fin n → F),
        MvPolynomial.eval₂ (algebraMap F F) (scaledParameterVector (c, a, b)) B ≠ 0 →
        (scaledLinePlanePolynomial P c a b).totalDegree ≤ d ∧
        Irreducible ((scaledLinePlanePolynomial P c a b).map (algebraMap F (AlgebraicClosure F)))) →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {P}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  obtain ⟨L, hL, curve⟩ := exists_scaledLineFiber_error_of_absolutelyIrreducible.{u} d
  refine ⟨L+2*H, by linarith, ?_⟩
  intro F _ _ n P hP B hB complexity good
  rw [card_hypersurface_quotient_hom_eq_zeroSet]
  have q2 : (2 : ℝ) ≤ Nat.card F := by
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast (Fintype.one_lt_card (α := F))
  have main := monic_hypersurface_relative_error_of_scaled_lines (F := F) P hP B hB L hL
    (fun c a b hg => curve F F n P c a b (good c a b hg).1 (good c a b hg).2)
  exact main.trans ((add_le_add le_rfl
    (div_le_div_of_nonneg_right complexity (by linarith : 0 ≤ (Nat.card F : ℝ) - 1))).trans
    (sqrt_error_uniform q2 hH))

end ProfiniteDomain.PointBounds
