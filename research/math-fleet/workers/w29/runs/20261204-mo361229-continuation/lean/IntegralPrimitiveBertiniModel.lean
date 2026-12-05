namespace ProfiniteDomain.PointBounds

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open NumberField Polynomial ProfiniteDomain.GenericLine

/-- A primitive Bertini equation for an arithmetic function field gives an
integral monic model that simultaneously realizes its fraction field and has
uniform square-root point error in good residue characteristics. -/
theorem exists_integral_bertini_model_of_primitive_data
    (k K : Type) [Field k] [NumberField k] [Field K] [Algebra k K] {n : ℕ}
    (t : Fin (n+1) → K) (y : K) (P : Polynomial (MvPolynomial (Fin (n+1)) k)) (hP : P.Monic)
    (hker : ∀ f, eval₂ (MvPolynomial.aeval t).toRingHom y f = 0 ↔ P ∣ f)
    (hgen : IntermediateField.adjoin k (Set.range t ∪ {y}) = ⊤)
    (E : Type) [Field E] [Algebra k E] (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun i : Fin n × Fin 3 => p i.1 i.2))
    (hpar : IntermediateField.adjoin k (Set.range fun i : Fin n × Fin 3 => p i.1 i.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E)))) :
    ∃ (s : ℤ), s ≠ 0 ∧
      ∃ Q : Polynomial (MvPolynomial (Fin (n+1)) (Localization.Away (s : RingOfIntegers k))),
      let O := Localization.Away (s : RingOfIntegers k)
      let A := AdjoinRoot Q
      Q.Monic ∧ IsDomain A ∧ (∃ α : Algebra A K, @IsFractionRing A _ K _ α) ∧
      ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
        ∀ (F : Type) [Field F] [Fintype F] [Algebra O F], (z : F) ≠ 0 →
        let Q' := Q.map (MvPolynomial.map (algebraMap O F))
        |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
          (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  obtain ⟨s,hs,Q,hQ,heq⟩ := ArithmeticSpecialization.exists_monic_model_over_integer_open k P hP
  let R := RingOfIntegers k
  let O := Localization.Away (s : R)
  let ρ := Spreading.awayToFraction R k (s : R) hs
  letI : IsDomain O := IsLocalization.Away.isDomain _ hs
  letI : Algebra O k := ρ.toRingHom.toAlgebra
  letI : IsScalarTower R O k := IsScalarTower.of_algebraMap_eq fun x => (ρ.commutes x).symm
  letI : IsFractionRing O k := IsFractionRing.isFractionRing_of_isLocalization
    (Submonoid.powers (s : R)) O k (powers_le_nonZeroDivisors_of_noZeroDivisors hs)
  have hp : Q.map (MvPolynomial.map (algebraMap O k)) = P := heq
  obtain ⟨hdom, hfrac⟩ := Spreading.fraction_field_of_primitive_monic_lift O k K t y Q hQ
    (fun f => by rw [hp]; exact hker f) hgen
  refine ⟨s, fun h => hs (by rw [h, Int.cast_zero]), Q,hQ,hdom,hfrac,?_⟩
  apply sqrt_bound_of_integral_primitive_bertini_data O k E
    (fun B hB => ArithmeticSpecialization.preserve_nonzero_localized_polynomial k (s : R) B hB)
    Q hQ p hind hpar
  rw [hp]
  exact habs

end ProfiniteDomain.PointBounds
