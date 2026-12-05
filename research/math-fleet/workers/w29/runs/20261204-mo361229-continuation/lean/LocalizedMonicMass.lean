namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ArithmeticCoefficientFibers PointBounds


set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
/-- A uniform geometric estimate over a number ring gives the arithmetic
leading mass, with the integral algebra and its actual coefficient maps. -/
theorem actual_model_mass_of_residue_estimate
    (K A : Type) [Field K] [NumberField K] [CommRing A] [Algebra (RingOfIntegers K) A]
    [Algebra.FiniteType ℤ A] (d M : ℕ) (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (upper : ∀ (F : Type) [Field F] [Finite F] [Algebra (RingOfIntegers K) F],
      Nat.card (A →ₐ[RingOfIntegers K] F) ≤ M * Nat.card F ^ d)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (RingOfIntegers K) F], (z : F) ≠ 0 →
      |(Nat.card (A →ₐ[RingOfIntegers K] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤
        C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  classical
  let O := RingOfIntegers K
  let e := NumberFieldClosedPointMass.heightOneEquivMaximal K
  have fin : {p : HeightOneSpectrum O | (z : O) ∈ p.asIdeal}.Finite :=
    Set.Finite.preimage e.injective.injOn
      (NumberFieldClosedPointMass.finite_closed_points_of_dimension_one O (z : O) (Int.cast_ne_zero.mpr hz))
  let bad := fin.toFinset
  apply actual_mass_order_one_finite_exceptions K A d M C hC bad
    (fun _ => M) (fun _ _ => le_rfl)
  · intro p F _ _ _
    let k := O ⧸ p.asIdeal
    letI : Algebra O F := ((algebraMap k F).comp (Ideal.Quotient.mk p.asIdeal)).toAlgebra
    letI : IsScalarTower O k F := IsScalarTower.of_algebraMap_eq fun _ => rfl
    exact (Nat.card_congr (coefficient_fiber_points_equiv O A F p.asIdeal)).le.trans
      (upper F)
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
    change Nat.card (coefficientQuotientRing K A p →ₐ[k] k) = Nat.card (A →ₐ[O] k) at hc
    rw [hc]
    simpa only [Ideal.absNorm_apply, Submodule.cardQuot_apply] using h

set_option maxHeartbeats 2000000 in
/-- For a monic model over a rational integer open of a number ring, the
logarithmic arithmetic mass has leading coefficient one. -/
theorem localized_monic_model_mass_one
    (K : Type) [Field K] [NumberField K] (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : RingOfIntegers K)))) (hQ : Q.Monic)
    (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away (s : RingOfIntegers K)) F],
      (z : F) ≠ 0 → let Q' := Q.map (MvPolynomial.map (algebraMap (Localization.Away (s : RingOfIntegers K)) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin d) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^d - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    let L := Localization.Away (s : RingOfIntegers K)
    let A := AdjoinRoot Q
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  let O := RingOfIntegers K
  let L := Localization.Away (s : O)
  let A := AdjoinRoot Q
  letI : Algebra O A := localized_monic_coefficient_algebra O (s : O) Q
  letI : Algebra L A := localized_monic_open_algebra O (s : O) Q
  letI : IsScalarTower O L A := localized_monic_coefficient_tower O (s : O) Q
  letI : Algebra.FiniteType ℤ L := Algebra.FiniteType.trans (R := ℤ) (S := O) (A := L) inferInstance inferInstance
  let V := MvPolynomial (Fin d) L
  letI : Module.Finite V A := hQ.finite_adjoinRoot
  have ftV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (R := ℤ) (S := L) (A := V) inferInstance inferInstance
  have ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (R := ℤ) (S := V) (A := A) ftV inferInstance
  have rebase (β γ : Algebra ℤ A) (h : @Algebra.FiniteType ℤ A _ _ β) : @Algebra.FiniteType ℤ A _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra _) := rebase _ _ ftA
  apply actual_model_mass_of_residue_estimate K A d Q.natDegree (s*z) (mul_ne_zero hs hz) C hC
  · intro F _ _ _
    exact monic_localized_model_points_le O F (s : O) d Q hQ
  · intro F _ _ _ hn
    have hsz : (s : F) * (z : F) ≠ 0 := by simpa only [Int.cast_mul] using hn
    have hu : IsUnit (algebraMap O F (s : O)) := by
      rw [map_intCast]; exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hsz)
    let j : L →+* F := IsLocalization.Away.lift (s : O) hu
    letI : Algebra L F := j.toAlgebra
    letI : IsScalarTower O L F := IsScalarTower.of_algebraMap_eq fun x =>
      (IsLocalization.Away.lift_eq (s : O) hu x).symm
    rw [Nat.card_congr (localized_coefficient_hom_equiv O L A F (s : O))]
    rw [monic_model_specialization_points L F Q]
    exact good F (right_ne_zero_of_mul hsz)

end ProfiniteDomain.ArithmeticGlobalMass
