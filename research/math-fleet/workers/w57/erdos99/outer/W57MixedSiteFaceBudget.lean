import Mathlib

/-!
# Mixed original sites and exact lattice occupancy

Candidate arithmetic interfaces only; not compiled.
See MIXED-SITE-FACE-INJECTION.md for the geometric and combinatorial hypotheses.
-/

namespace W57.MixedSiteFaceBudget

theorem cyclic_mixed_budget
    (c z : ℕ) (hc : c ≤ 3) (hmix : c + z ≤ 4) :
    5 * c + 3 * z ≤ 18 := by
  omega

theorem mixed_site_budget
    (m n N h missing f₀ f₁ f₂ : ℕ)
    (hm : m + missing = N)
    (hinj : n ≤ m + f₀)
    (hinc : 6 * m = f₁ + 2 * f₂)
    (hface : f₀ + f₁ + f₂ ≤ 2 * N)
    (hmask : 5 * f₂ + 9 * f₀ ≤ 18 * missing + 12 * h) :
    34 * m + 14 * n ≤ 28 * N + 12 * h := by
  omega

theorem optimizer_budget
    (m n N h missing f₀ f₁ f₂ τ : ℕ)
    (hm : m + missing = N)
    (hinj : n ≤ m + f₀)
    (hinc : 6 * m = f₁ + 2 * f₂)
    (hface : f₀ + f₁ + f₂ ≤ 2 * N)
    (hmask : 5 * f₂ + 9 * f₀ ≤ 18 * missing + 12 * h)
    (hopt : h + 1 ≤ τ) :
    34 * m + 14 * n + 12 ≤ 28 * N + 12 * τ := by
  have hb := mixed_site_budget m n N h missing f₀ f₁ f₂ hm hinj hinc hface hmask
  omega

end W57.MixedSiteFaceBudget
