namespace ProfiniteDomain.ArithmeticGlobalMass

open NumberField IsDedekindDomain Filter Topology
open ArithmeticCoefficientFibers PointBounds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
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
    let A := AdjoinRoot P
    Tendsto (fun t : ℝ => (∑' m : MaximalSpectrum A, pointWeight A d t m) /
      Real.log (1/t)) (𝓝[>] 0) (𝓝 1) := by
  let O := RingOfIntegers K
  let V := MvPolynomial (Fin d) O
  let A := AdjoinRoot P
  letI : Module.Finite V A := hP.finite_adjoinRoot
  have ftV : Algebra.FiniteType ℤ V := Algebra.FiniteType.trans (R := ℤ) (S := O) (A := V) inferInstance inferInstance
  have ftA : Algebra.FiniteType ℤ A := Algebra.FiniteType.trans (R := ℤ) (S := V) (A := A) ftV inferInstance
  have rebase (β γ : Algebra ℤ A) (h : @Algebra.FiniteType ℤ A _ _ β) : @Algebra.FiniteType ℤ A _ _ γ := by
    cases Subsingleton.elim β γ
    exact h
  letI : @Algebra.FiniteType ℤ A _ _ (Ring.toIntAlgebra _) := rebase _ _ ftA
  apply actual_model_mass_of_residue_estimate K A d P.natDegree z hz C hC
  · intro F _ _ _
    exact monic_model_points_le O F d P hP
  · intro F _ _ _ hn
    rw [monic_model_specialization_points O F P]
    exact good F hn

end ProfiniteDomain.ArithmeticGlobalMass
