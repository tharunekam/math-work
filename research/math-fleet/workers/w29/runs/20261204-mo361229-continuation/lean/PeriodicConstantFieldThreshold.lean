namespace ProfiniteDomain.ConstantFieldPoints

/-- A single uniform point estimate over the full constants controls every restriction
fiber, including all algebra structures on the target finite field. -/
theorem periodic_threshold_of_constant_field
    (k E A : Type) [Field k] [Field E] [CommRing A] [Finite k] [Finite E]
    [Algebra k E] [Algebra k A] [Algebra E A] [IsScalarTower k E A]
    [Algebra.FiniteType k A] (d : ℕ)
    (hgeom : ∀ ε : ℝ, 0 < ε → ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra E F] [Finite F],
      M ≤ Nat.card F → |(Nat.card (A →ₐ[E] F) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ (F : Type) [Field F] [Algebra k F] [Finite F], M ≤ Nat.card F →
      |(Nat.card (A →ₐ[k] F) : ℝ) / (Nat.card F : ℝ)^d -
        (if Module.finrank k E ∣ Module.finrank k F then (Module.finrank k E : ℝ) else 0)| ≤ ε := by
  classical
  let r : ℝ := Module.finrank k E
  have hr : 0 < r := by
    dsimp only [r]
    exact_mod_cast (Module.finrank_pos (R := k) (M := E))
  let δ := ε / r
  have hδ : 0 < δ := div_pos hε hr
  obtain ⟨M, hM⟩ := hgeom δ hδ
  refine ⟨M, ?_⟩
  intro F _ _ _ hF
  let ι := IsScalarTower.toAlgHom k E A
  have fibers (η : E →ₐ[k] F) :
      |(Nat.card (constantPointFiber ι η) : ℝ) / (Nat.card F : ℝ)^d - 1| ≤ δ := by
    letI : Algebra E F := η.toRingHom.toAlgebra
    letI : IsScalarTower k E F := IsScalarTower.of_algebraMap_eq fun x => (η.commutes x).symm
    have heq : IsScalarTower.toAlgHom k E F = η := AlgHom.ext fun _ => rfl
    have hc := Nat.card_congr (constantPointFiberEquiv (k := k) (E := E) (A := A) (F := F))
    rw [heq] at hc
    simpa only [ι, hc] using hM F hF
  apply (relative_error_periodic_of_fiber_bounds ι ((Nat.card F : ℝ)^d) δ fibers).trans
  split_ifs
  · change r * (ε / r) ≤ ε
    exact le_of_eq (by field_simp)
  · simpa using hε.le

end ProfiniteDomain.ConstantFieldPoints
