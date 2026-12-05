namespace ProfiniteDomain.PointBounds

open scoped TensorProduct nonZeroDivisors

/-- Uniform geometric point estimates on positive-dimensional, geometrically integral
algebras imply a single positive Frobenius orbit for each integral affine algebra.
The constant extension and the dense open carrying it are constructed here. -/
theorem integral_periodic_threshold_of_geometric
    (k A : Type) [Field k] [Finite k] [CommRing A] [IsDomain A] [Algebra k A]
    [Algebra.FiniteType k A] (d : ℕ) (hd : ringKrullDim A = d)
    (geom : ∀ (E B : Type) [Field E] [Finite E] [CommRing B] [Algebra E B]
      [Algebra.FiniteType E B] [IsDomain (B ⊗[E] AlgebraicClosure E)] (n : ℕ),
      ringKrullDim B = (n : WithBot ℕ∞) + 1 →
      ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra E F] [Finite F],
        M ≤ Nat.card F → |(Nat.card (B →ₐ[E] F) : ℝ) / (Nat.card F : ℝ)^(n+1) - 1| ≤ ε) :
    ∃ r : ℕ, 0 < r ∧ ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
      ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
        |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
          (if r ∣ Module.finrank k F then (r : ℝ) else 0)| ≤ ε := by
  classical
  cases d with
  | zero =>
    have hle : Ring.KrullDimLE 0 A := Ring.krullDimLE_iff.mpr hd.le
    letI : Module.Finite k A := (Module.finite_iff_krullDimLE_zero k A).mpr hle
    refine ⟨Module.finrank k A, Module.finrank_pos, fun ε hε => ⟨0, ?_⟩⟩
    intro F _ _ _ _
    rw [natCard_points_of_domain_dim_zero k A F hle]
    split_ifs <;> simpa using hε.le
  | succ n =>
    let K := FractionRing A
    let E := algebraicClosure k K
    letI : Finite E := (FiniteConstants.fractionRing_constants_finite k A K).2
    obtain ⟨f, hf, g, _, _, hL⟩ := FiniteConstants.exists_away_over_constants k A K
    let L := Localization.Away f
    letI : Algebra E L := g.toRingHom.toAlgebra
    obtain ⟨htower, hft, hdom⟩ := hL
    letI : IsScalarTower k E L := htower
    letI : Algebra.FiniteType E L := hft
    letI : IsDomain (L ⊗[E] AlgebraicClosure E) := hdom
    letI : Algebra.FiniteType k L :=
      Algebra.FiniteType.trans (R := k) (S := A) (A := L) inferInstance inferInstance
    have da : ringKrullDim A = (n : WithBot ℕ∞) + 1 := by simpa using hd
    have dl : ringKrullDim L = (n : WithBot ℕ∞) + 1 :=
      (ringKrullDim_away_eq_of_affine_domain k A f hf).trans da
    let common := (IsLocalization.atOne L (Localization.Away (1 : L))).restrictScalars k
    let r := Module.finrank k E
    refine ⟨r, Module.finrank_pos, fun ε hε => ?_⟩
    apply point_threshold_of_common_principal_open f (1 : L)
      (mem_nonZeroDivisors_of_ne_zero hf) (one_mem _) n da dl common
      (fun F _ _ => if r ∣ Module.finrank k F then (r : ℝ) else 0) _ hε
    intro δ hδ
    exact ConstantFieldPoints.periodic_threshold_of_constant_field k E L (n+1)
      (geom E L n dl) hδ

end ProfiniteDomain.PointBounds
