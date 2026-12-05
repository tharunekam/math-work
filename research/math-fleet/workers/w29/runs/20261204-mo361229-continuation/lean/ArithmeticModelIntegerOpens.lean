namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField Filter Topology PointBounds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-- Mass one persists on every nonempty integer open of the arithmetic model, using the same bounds on the remaining coefficient fibers. -/
theorem actual_model_integer_open_mass_of_residue_estimate
    (K A : Type) [Field K] [NumberField K] [CommRing A] [Algebra (RingOfIntegers K) A]
    [Algebra.FiniteType ℤ A] (d M : ℕ) (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (upper : ∀ (F : Type) [Field F] [Finite F] [Algebra (RingOfIntegers K) F],
      Nat.card (A →ₐ[RingOfIntegers K] F) ≤ M * Nat.card F ^ d)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (RingOfIntegers K) F], (z : F) ≠ 0 →
      |(Nat.card (A →ₐ[RingOfIntegers K] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤
        C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    ∀ w : ℤ, w ≠ 0 →
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away (w : A)),
      pointWeight (Localization.Away (w : A)) d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  intro w hw
  let O := RingOfIntegers K
  let T := Localization.Away (w : A)
  have ftT : Algebra.FiniteType ℤ T := Algebra.FiniteType.trans (R := ℤ) (S := A) (A := T) inferInstance inferInstance
  have rebase (β γ : Algebra ℤ T) (h : @Algebra.FiniteType ℤ T _ _ β) : @Algebra.FiniteType ℤ T _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ T _ _ (Ring.toIntAlgebra _) := rebase _ _ ftT
  have eq (F : Type) [Field F] [Algebra O F] (hne : (w : F) ≠ 0) :
      Nat.card (T →ₐ[O] F) = Nat.card (A →ₐ[O] F) := by
    let e := principalOpenPoints (k := O) (K := F) (w : A)
    let h (f : A →ₐ[O] F) : f (w : A) ≠ 0 := by simpa only [map_intCast] using hne
    exact Nat.card_congr (e.trans (Equiv.subtypeUnivEquiv h))
  apply actual_model_mass_of_residue_estimate K T d M (w*z) (mul_ne_zero hw hz) C hC
  · intro F _ _ _
    by_cases h : (w : F) = 0
    · let e := principalOpenPoints (k := O) (K := F) (w : A)
      haveI : IsEmpty (T →ₐ[O] F) := ⟨fun x => (e x).2 (by rw [map_intCast, h])⟩
      simp
    · rw [eq F h]
      exact upper F
  · intro F _ _ _ hn
    have h : (w : F) * (z : F) ≠ 0 := by simpa only [Int.cast_mul] using hn
    rw [eq F (left_ne_zero_of_mul h)]
    exact good F (right_ne_zero_of_mul h)

set_option maxHeartbeats 2000000 in
/-- For a monic model over a rational integer open of a number ring, the
logarithmic arithmetic mass has leading coefficient one. -/
theorem localized_monic_model_all_open_mass_one
    (K : Type) [Field K] [NumberField K] (s : ℤ) (hs : s ≠ 0) (d : ℕ)
    (Q : Polynomial (MvPolynomial (Fin d) (Localization.Away (s : RingOfIntegers K)))) (hQ : Q.Monic)
    (z : ℤ) (hz : z ≠ 0) (C : ℝ) (hC : 0 ≤ C)
    (good : ∀ (F : Type) [Field F] [Fintype F] [Algebra (Localization.Away (s : RingOfIntegers K)) F],
      (z : F) ≠ 0 → let Q' := Q.map (MvPolynomial.map (algebraMap (Localization.Away (s : RingOfIntegers K)) F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin d) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^d - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ))) :
    let L := Localization.Away (s : RingOfIntegers K)
    let A := AdjoinRoot Q
    ∀ w : ℤ, w ≠ 0 →
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum (Localization.Away (w : A)),
      pointWeight (Localization.Away (w : A)) d t m) /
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
  apply actual_model_integer_open_mass_of_residue_estimate K A d Q.natDegree (s*z) (mul_ne_zero hs hz) C hC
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
