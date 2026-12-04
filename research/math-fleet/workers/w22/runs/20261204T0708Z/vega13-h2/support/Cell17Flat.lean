import Cell17Factored
import Cell17Capacity

namespace W22Vega13.Cell17Affine
open scoped BigOperators
open AffineSelectors QuadraticCertificate

theorem sparse_half (x : Fin 13 → ℝ) (hs : (∑ j, x j) = 1)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ k, 0 ≤ evalLinear (forms k) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy graph s ≤ 1 :=
  sparse_half_of_rows x hs hx hf (Cell17Capacity.rows x hx hf)

#print axioms sparse_half
end W22Vega13.Cell17Affine
