import Mathlib

/-!
# Arithmetic interface for the exact lattice-hole insertion budget

Candidate, not compiled. See LATTICE-HOLE-INSERTION-BUDGET.md.
The geometric and incidence hypotheses are explicit: this file does not prove
them, and it does not establish any lattice-membership hypothesis for arbitrary
original optimizers.
-/

namespace W57.LatticeHoleBudget

theorem one_neighborhood_budget
    (m r₁ missing h f₁ f₂ : ℕ)
    (hm : m + missing = r₁)
    (hinc : 6 * m = f₁ + 2 * f₂)
    (hdouble : f₂ ≤ 3 * missing + 3 * h)
    (hface : f₁ + f₂ ≤ 2 * r₁) :
    9 * m ≤ 5 * r₁ + 3 * h := by
  omega

theorem two_neighborhood_budget
    (m r₁ r₂ missing h f₀ f₁ f₂ : ℕ)
    (hm : m + missing = r₁)
    (hinc : 6 * m = f₁ + 2 * f₂)
    (hdouble : f₂ ≤ 3 * missing + 3 * h)
    (hempty : missing ≤ 3 * f₀ + h)
    (hface : f₀ + f₁ + f₂ ≤ 2 * r₂) :
    26 * m ≤ 6 * r₂ + 8 * r₁ + 10 * h := by
  omega

theorem optimizer_budget
    (m r₁ r₂ missing h f₀ f₁ f₂ τ : ℕ)
    (hm : m + missing = r₁)
    (hinc : 6 * m = f₁ + 2 * f₂)
    (hdouble : f₂ ≤ 3 * missing + 3 * h)
    (hempty : missing ≤ 3 * f₀ + h)
    (hface : f₀ + f₁ + f₂ ≤ 2 * r₂)
    (hopt : h + 1 ≤ τ) :
    26 * m + 10 ≤ 6 * r₂ + 8 * r₁ + 10 * τ := by
  have hb := two_neighborhood_budget m r₁ r₂ missing h f₀ f₁ f₂
    hm hinc hdouble hempty hface
  omega

end W57.LatticeHoleBudget
