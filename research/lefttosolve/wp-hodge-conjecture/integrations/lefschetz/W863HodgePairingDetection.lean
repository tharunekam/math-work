import W863HodgePairingComparison

/-! The off-diagonal detection hypothesis follows from left nondegeneracy
of the full pairing, a decomposition of the test space, and the opposite
cross-type orthogonality. No geometric duality is assumed to be proved. -/
namespace W863HodgePairingDetection

open OMA.S_wp_hodge_conjecture W863OrdinaryHodge W863HomologyImage
open W863SingularClasses AlgebraicTopology.Singular W863TestSpan

variable {V U : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup U] [Module ℂ U]

theorem detects_off_of_full_pairing
    (O : Submodule ℂ V) (Diag Off : Submodule ℂ U)
    (B : V →ₗ[ℂ] (U →ₗ[ℂ] ℂ)) (hinj : Function.Injective B)
    (hsplit : ∀ u : U, ∃ uD ∈ Diag, ∃ uO ∈ Off, u = uD + uO)
    (hcross : ∀ y ∈ O, ∀ u ∈ Diag, B y u = 0)
    (y : V) (hy : y ∈ O) (hvanish : ∀ u ∈ Off, B y u = 0) :
    y = 0 := by
  apply hinj
  ext u
  obtain ⟨uD, hd, uO, ho, hu⟩ := hsplit u
  calc
    B y u = B y uD + B y uO := by rw [hu, map_add]
    _ = 0 := by rw [hcross y hy uD hd, hvanish uO ho, zero_add]
    _ = B 0 u := by simp

variable {n d k : ℕ} {X : Set (HSpace n)}

/-- The registered diagonal implies the complementary diagonal type if the
full pairing is left-nondegenerate and both type decompositions have the
stated cross-orthogonality. -/
theorem mem_diagonal_type_of_full_pairing
    (hX : SmoothProj n d X) (z : rationalHomology (2*k) X)
    (hz : z ∈ diagonal hX k)
    (x : V) (D O : Submodule ℂ V)
    (Diag Off : Submodule ℂ (Cohomology ℂ (TopCat.of X) (2*k)))
    (B : V →ₗ[ℂ] (Cohomology ℂ (TopCat.of X) (2*k) →ₗ[ℂ] ℂ))
    (hinj : Function.Injective B)
    (hOff : Off ≤ testSpan hX k)
    (hcompare : ∀ u, B x u =
      cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
        (qToCHomology (TopCat.of X) (2*k) z))
    (hdecomp : ∃ xD ∈ D, ∃ xO ∈ O, x = xD + xO)
    (hsplit : ∀ u, ∃ uD ∈ Diag, ∃ uO ∈ Off, u = uD + uO)
    (horth : ∀ xD ∈ D, ∀ u ∈ Off, B xD u = 0)
    (hcross : ∀ xO ∈ O, ∀ u ∈ Diag, B xO u = 0) :
    x ∈ D := by
  apply W863HodgePairingComparison.mem_diagonal_type_of_pairing
    hX z hz x D O Off B hOff hcompare hdecomp horth
  intro y hy hvanish
  exact detects_off_of_full_pairing O Diag Off B hinj hsplit hcross y hy hvanish

end W863HodgePairingDetection
