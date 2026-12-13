import W863TestSpan

/-! Conditional passage from registered diagonal homology to the diagonal
part of a complementary-degree cohomology decomposition. The actual
Poincare pairing comparison and Hodge decomposition are explicit inputs. -/
namespace W863HodgePairingComparison

open OMA.S_wp_hodge_conjecture W863OrdinaryHodge W863HomologyImage
open W863SingularClasses AlgebraicTopology.Singular W863TestSpan

variable {n d k : ℕ} {X : Set (HSpace n)}
variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- Only the inclusion of actual off-diagonal tests in the registered span
is needed in this direction. Orthogonality and detection on the off-diagonal
summand are kept separate from the comparison of evaluations. -/
theorem mem_diagonal_type_of_pairing
    (hX : SmoothProj n d X) (z : rationalHomology (2*k) X)
    (hz : z ∈ diagonal hX k)
    (x : V) (D O : Submodule ℂ V)
    (Off : Submodule ℂ (Cohomology ℂ (TopCat.of X) (2*k)))
    (B : V →ₗ[ℂ] (Cohomology ℂ (TopCat.of X) (2*k) →ₗ[ℂ] ℂ))
    (hOff : Off ≤ testSpan hX k)
    (hcompare : ∀ u, B x u =
      cohomologyEquivDualHomology ℂ (TopCat.of X) (2*k) u
        (qToCHomology (TopCat.of X) (2*k) z))
    (hdecomp : ∃ xD ∈ D, ∃ xO ∈ O, x = xD + xO)
    (horth : ∀ xD ∈ D, ∀ u ∈ Off, B xD u = 0)
    (hdetect : ∀ xO ∈ O, (∀ u ∈ Off, B xO u = 0) → xO = 0) :
    x ∈ D := by
  obtain ⟨xD, hd, xO, ho, hx⟩ := hdecomp
  have hzO : ∀ u ∈ Off, B x u = 0 := by
    intro u hu
    exact (hcompare u).trans
      ((mem_diagonal_iff_annihilates_span hX k z).mp hz u (hOff hu))
  have hzero : xO = 0 := by
    apply hdetect xO ho
    intro u hu
    calc
      B xO u = B xD u + B xO u := by rw [horth xD hd u hu, zero_add]
      _ = B x u := by rw [hx, map_add, LinearMap.add_apply]
      _ = 0 := hzO u hu
  rw [hx, hzero, add_zero]
  exact hd

end W863HodgePairingComparison
