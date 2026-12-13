import W863HodgePairingDetection

/-! The top-degree bidegree selection rule implies both cross-type
orthogonality hypotheses of the complementary pairing comparison. The
actual cup-product bidegree selection rule is still a geometric input. -/
namespace W863HodgeBidegreeOrthogonality

variable {V U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U]

/-- A diagonal component pairs trivially with the whole span of off-diagonal
components if nonzero pairings require complementary bidegrees. -/
theorem diagonal_left (P : ℕ → ℕ → Submodule ℂ V)
    (Q : ℕ → ℕ → Submodule ℂ U) (d a : ℕ)
    (B : V →ₗ[ℂ] (U →ₗ[ℂ] ℂ))
    (htop : ∀ p q r s, ∀ x ∈ P p q, ∀ y ∈ Q r s,
      ¬ (p+r = d ∧ q+s = d) → B x y = 0)
    (x : V) (hx : x ∈ P a a) (y : U)
    (hy : y ∈ Submodule.span ℂ {u | ∃ r s : ℕ, r ≠ s ∧ u ∈ Q r s}) :
    B x y = 0 := by
  have hle : Submodule.span ℂ {u | ∃ r s : ℕ, r ≠ s ∧ u ∈ Q r s}
      ≤ LinearMap.ker (B x) := by
    apply Submodule.span_le.mpr
    intro u hu
    obtain ⟨r, s, hrs, hq⟩ := hu
    apply LinearMap.mem_ker.mpr
    apply htop a a r s x hx u hq
    intro he
    exact hrs (Nat.add_left_cancel (he.1.trans he.2.symm))
  exact LinearMap.mem_ker.mp (hle hy)

/-- The opposite cross-type orthogonality follows by taking the kernel
of evaluation at a diagonal vector on the right. -/
theorem diagonal_right (P : ℕ → ℕ → Submodule ℂ V)
    (Q : ℕ → ℕ → Submodule ℂ U) (d b : ℕ)
    (B : V →ₗ[ℂ] (U →ₗ[ℂ] ℂ))
    (htop : ∀ p q r s, ∀ x ∈ P p q, ∀ y ∈ Q r s,
      ¬ (p+r = d ∧ q+s = d) → B x y = 0)
    (x : V)
    (hx : x ∈ Submodule.span ℂ {v | ∃ p q : ℕ, p ≠ q ∧ v ∈ P p q})
    (y : U) (hy : y ∈ Q b b) : B x y = 0 := by
  let E : V →ₗ[ℂ] ℂ :=
    { toFun := fun v => B v y
      map_add' := by
        intro v w
        rw [map_add, LinearMap.add_apply]
      map_smul' := by
        intro c v
        simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply] }
  have hle : Submodule.span ℂ {v | ∃ p q : ℕ, p ≠ q ∧ v ∈ P p q}
      ≤ LinearMap.ker E := by
    apply Submodule.span_le.mpr
    intro v hv
    obtain ⟨p, q, hpq, hp⟩ := hv
    apply LinearMap.mem_ker.mpr
    change B v y = 0
    apply htop p q b b v hp y hy
    intro he
    exact hpq (Nat.add_right_cancel (he.1.trans he.2.symm))
  exact LinearMap.mem_ker.mp (hle hx)

end W863HodgeBidegreeOrthogonality
