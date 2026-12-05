namespace ProfiniteDomain.PointBounds

open Polynomial ProfiniteDomain.GenericLine

universe u
noncomputable section

/-- A monic hypersurface has the expected number of field-valued points up to
any prescribed relative error whenever all line sections outside one proper
parameter locus are absolutely irreducible of uniformly bounded degree. -/
theorem exists_monic_quotient_point_threshold_of_good_lines
    {k : Type u} [Field k] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (B : MvPolynomial (Fin n × Fin 3) k) (hB : B ≠ 0) (d : ℕ)
    (hsections : ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F]
      (c : Fin n → Fˣ) (a b : Fin n → F),
      MvPolynomial.eval₂ (algebraMap k F) (scaledParameterVector (c, a, b)) B ≠ 0 →
      (scaledLinePlanePolynomial P c a b).totalDegree ≤ d ∧
      Irreducible ((scaledLinePlanePolynomial P c a b).map
        (algebraMap F (AlgebraicClosure F))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F], M ≤ Nat.card F →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  obtain ⟨C, hC, hcurve⟩ := exists_scaledLineFiber_error_of_absolutelyIrreducible.{u} d
  obtain ⟨M, hM⟩ := exists_monic_hypersurface_relative_error_threshold
    P hP B hB C hC hε
  refine ⟨M, ?_⟩
  intro F _ _ _ hq
  rw [card_hypersurface_quotient_hom_eq_zeroSet]
  apply hM F hq
  intro c a b hgood
  obtain ⟨hdeg, hirr⟩ := hsections F c a b hgood
  exact hcurve k F n P c a b hdeg hirr

/-- Spread the generic plane section out over the polynomial ring on its actual
Bertini parameters and apply the point-count theorem over every large finite
extension. The hypotheses on the parameters themselves identify their fraction
field, so no separate integral model or exceptional-locus data are required. -/
theorem exists_monic_quotient_point_threshold_of_generic_plane
    {k E : Type u} [Field k] [Field E] [Algebra k E] {n : ℕ}
    (P : Polynomial (MvPolynomial (Fin (n + 1)) k)) (hP : P.Monic)
    (p : Fin n → Fin 3 → E)
    (hind : AlgebraicIndependent k (fun q : Fin n × Fin 3 => p q.1 q.2))
    (hgen : IntermediateField.adjoin k
      (Set.range fun q : Fin n × Fin 3 => p q.1 q.2) = ⊤)
    (habs : Irreducible ((Bivariate.equivMvPolynomial E
      (P.map (MvPolynomial.aeval (genericLinePolynomialCoordinates p)).toRingHom)).map
        (algebraMap E (AlgebraicClosure E))))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type u) [Field F] [Fintype F] [Algebra k F], M ≤ Nat.card F →
      |(Nat.card ((Polynomial (MvPolynomial (Fin (n + 1)) k) ⧸ Ideal.span {P}) →ₐ[k] F) : ℝ) /
        (Nat.card F : ℝ) ^ (n + 1) - 1| ≤ ε := by
  classical
  let D := MvPolynomial (Fin n × Fin 3) k
  let ev : D →ₐ[k] E := MvPolynomial.aeval fun q => p q.1 q.2
  letI : Algebra D E := ev.toRingHom.toAlgebra
  haveI : IsScalarTower k D E := IsScalarTower.of_algebraMap_eq fun c => (ev.commutes c).symm
  let e : FractionRing D ≃ₐ[k] E :=
    (hind.aevalEquivField.trans (IntermediateField.equivOfEq hgen)).trans IntermediateField.topEquiv
  let eD : FractionRing D ≃ₐ[D] E :=
    { e.toRingEquiv with
      commutes' := fun a => hind.aevalEquivField_algebraMap_apply_coe a }
  haveI : IsFractionRing D E := IsFractionRing.of_algEquiv eD
  let Xp : Fin n → Fin 3 → D := fun i j => MvPolynomial.X (i, j)
  have hmap (i : Fin n) (j : Fin 3) : algebraMap D E (Xp i j) = p i j := by
    change ev (MvPolynomial.X (i, j)) = _
    exact MvPolynomial.aeval_X (fun q : Fin n × Fin 3 => p q.1 q.2) (i, j)
  have hgeneric : (fun i j => algebraMap D E (Xp i j)) = p :=
    funext fun i => funext (hmap i)
  obtain ⟨B, hB, d, hspecial⟩ :=
    exists_away_genericLine_absolutelyIrreducible (E := E) Xp
      (fun i => MvPolynomial.X_ne_zero (i, 0)) P (by rwa [hgeneric])
  refine exists_monic_quotient_point_threshold_of_good_lines P hP B hB d ?_ hε
  intro F _ _ _ c a b hgood
  let v := scaledParameterVector (c, a, b)
  let φ : D →ₐ[k] F := MvPolynomial.aeval v
  have hφ (i : Fin n) (j : Fin 3) : φ (Xp i j) = v (i, j) := by
    exact MvPolynomial.aeval_X v (i, j)
  have hden (i : Fin n) : φ (Xp i 0) ≠ 0 := by
    rw [hφ]
    simpa [v, scaledParameterVector] using (c i).ne_zero
  have hs := hspecial F φ hgood hden
  simpa only [hφ, scaledLinePlanePolynomial, v] using hs

end
end ProfiniteDomain.PointBounds
