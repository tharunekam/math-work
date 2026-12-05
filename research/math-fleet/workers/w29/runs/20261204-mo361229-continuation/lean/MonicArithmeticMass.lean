namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ArithmeticCoefficientFibers PointBounds

set_option maxHeartbeats 1800000 in
/-- A uniform square-root bound outside one integer on an integral monic model
gives leading closed-point mass one. The exceptional fibers themselves may have
many components; their monic upper bound suffices at every extension degree. -/
theorem monic_model_mass_one_of_integer_estimate
    (K : Type) [Field K] [NumberField K] (d : ℕ)
    (P : Polynomial (MvPolynomial (Fin d) (RingOfIntegers K))) (hP : P.Monic)
    (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (RingOfIntegers K) F], (z : F) ≠ 0 →
      let P' := P.map (MvPolynomial.map (algebraMap (RingOfIntegers K) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin d) F) ⧸ Ideal.span {P'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^d - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    let A := Polynomial (MvPolynomial (Fin d) (RingOfIntegers K)) ⧸ Ideal.span {P}
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  classical
  let O := RingOfIntegers K
  let A := Polynomial (MvPolynomial (Fin d) O) ⧸ Ideal.span {P}
  letI : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (R := ℤ) (S := O) (A := A)
    inferInstance inferInstance
  let e := NumberFieldClosedPointMass.heightOneEquivMaximal K
  have fin : {p : HeightOneSpectrum O | (z : O) ∈ p.asIdeal}.Finite :=
    Set.Finite.preimage e.injective.injOn
      (NumberFieldClosedPointMass.finite_closed_points_of_dimension_one O (z : O) (Int.cast_ne_zero.mpr hz))
  let bad := fin.toFinset
  apply actual_mass_order_one_finite_exceptions K A d P.natDegree C hC bad
    (fun _ => P.natDegree) (fun _ _ => le_rfl)
  · intro p F _ _ _
    let k := O ⧸ p.asIdeal
    letI : Algebra O F := ((algebraMap k F).comp (Ideal.Quotient.mk p.asIdeal)).toAlgebra
    letI : IsScalarTower O k F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (Nat.card_congr (coefficient_fiber_points_equiv O A F p.asIdeal)).le.trans
      (monic_model_points_le O F d P hP)
  · intro p hp
    let k := O ⧸ p.asIdeal
    letI : p.asIdeal.IsMaximal := p.isMaximal
    letI := Ideal.Quotient.field p.asIdeal
    letI : Fintype k := Fintype.ofFinite _
    have hzF : (z : k) ≠ 0 := by
      intro hh
      apply hp
      apply fin.mem_toFinset.mpr
      exact Ideal.Quotient.eq_zero_iff_mem.mp (by simpa only [map_intCast] using hh : Ideal.Quotient.mk p.asIdeal (z : O) = 0)
    have h := good k hzF
    have hc := Nat.card_congr (coefficient_fiber_points_equiv O A k p.asIdeal)
    have hspecial := monic_model_specialization_points O k P
    change Nat.card (coefficientQuotientRing K A p →ₐ[k] k) = Nat.card (A →ₐ[O] k) at hc
    rw [hc, hspecial]
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h

end ProfiniteDomain.ArithmeticGlobalMass
