namespace ProfiniteDomain.PointBounds

open Polynomial ProfiniteDomain.GenericLine

attribute [local instance] MvPolynomial.algebraMvPolynomial

/-- Move the generic plane condition on the original number-field equation to
its actual integral equation and its polynomial ring of Bertini parameters. -/
theorem sqrt_bound_of_integral_primitive_bertini_data
    (O k E : Type) [CommRing O] [IsDomain O] [Field k] [Field E]
    [Algebra O k] [IsFractionRing O k] [Algebra k E] {n : ℕ}
    (keep : ∀ (B : MvPolynomial (Fin n × Fin 3) O), B ≠ 0 → ∃ z : ℤ, z ≠ 0 ∧
      ∀ (F : Type) [Field F] (φ : O →+* F), (z : F) ≠ 0 → B.map φ ≠ 0)
    (Q : Polynomial (MvPolynomial (Fin (n+1)) O)) (hQ : Q.Monic) (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun i : Fin n × Fin 3 => p i.1 i.2))
    (hgen : IntermediateField.adjoin k (Set.range fun i : Fin n × Fin 3 => p i.1 i.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      ((Q.map (MvPolynomial.map (algebraMap O k))).map
        (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
          (algebraMap E (AlgebraicClosure E)))) :
    ∃ z : ℤ, z ≠ 0 ∧ ∃ C : ℝ, 0 ≤ C ∧
      ∀ (F : Type) [Field F] [Fintype F] [Algebra O F], (z : F) ≠ 0 →
      let Q' := Q.map (MvPolynomial.map (algebraMap O F))
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n+1)) F) ⧸ Ideal.span {Q'}) →ₐ[F] F) : ℝ) /
        (Nat.card F : ℝ)^(n+1) - 1| ≤ C * (Nat.card F : ℝ)^(-(1/2 : ℝ)) := by
  let D := MvPolynomial (Fin n × Fin 3) O
  let V := MvPolynomial (Fin n × Fin 3) k
  let ev : V →ₐ[k] E := MvPolynomial.aeval fun i => p i.1 i.2
  letI : Algebra V E := ev.toRingHom.toAlgebra
  letI : IsScalarTower k V E := IsScalarTower.of_algebraMap_eq fun c => (ev.commutes c).symm
  let e : FractionRing V ≃ₐ[k] E :=
    (hind.aevalEquivField.trans (IntermediateField.equivOfEq hgen)).trans IntermediateField.topEquiv
  let eV : FractionRing V ≃ₐ[V] E :=
    { e.toRingEquiv with commutes' := fun a => hind.aevalEquivField_algebraMap_apply_coe a }
  letI : IsFractionRing V E := IsFractionRing.of_algEquiv eV
  letI : Algebra D E := (ev.toRingHom.comp (algebraMap D V)).toAlgebra
  letI : IsScalarTower D V E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsFractionRing D E := Spreading.fraction_ring_of_integral_parameters O k E _
  letI : Algebra O E := ((algebraMap k E).comp (algebraMap O k)).toAlgebra
  letI : IsScalarTower O k E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : IsScalarTower O D E := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap k E (algebraMap O k x) = ev (MvPolynomial.map (algebraMap O k) (MvPolynomial.C x))
    rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ev.commutes]
  have hparam : (fun i j => algebraMap D E (MvPolynomial.X (i,j))) = p := by
    funext i j
    change ev (MvPolynomial.map (algebraMap O k) (MvPolynomial.X (i,j))) = _
    rw [MvPolynomial.map_X]
    exact MvPolynomial.aeval_X (fun i : Fin n × Fin 3 => p i.1 i.2) (i,j)
  apply monic_model_sqrt_bound_of_specialization O keep Q hQ E
  rw [hparam]
  have ePoly : IsScalarTower O k E[X] := IsScalarTower.of_algebraMap_eq fun x => by
    change C ((algebraMap k E) ((algebraMap O k) x)) = _
    rfl
  simpa only [Polynomial.map_map, aeval_comp_scalar_map (O := O) (F := k)] using habs

end ProfiniteDomain.PointBounds
