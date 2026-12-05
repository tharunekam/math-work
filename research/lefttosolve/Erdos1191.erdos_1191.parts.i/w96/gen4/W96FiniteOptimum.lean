import W96HorizonTen
import W96FiniteOrder

/-! Truncating finite Sidon certificates and the exact feasibility criterion for
all integer coefficients through horizon ten. -/

namespace W96FiniteOptimum

/-- A bounded tuple can be truncated at any earlier rank and its caps enlarged. -/
theorem prefix_of_shorter {r c c' : ℕ → ℕ} {h H : ℕ} (hr : Monotone r)
    (short : h ≤ H) (enlarge : ∀ j ≤ h, c j ≤ c' j)
    (witness : W69Compact.Prefix r c H) : W69Compact.Prefix r c' h :=
  W96FiniteOrder.prefix_of_shorter hr short enlarge witness

/-- Through horizon ten the exact integer feasibility threshold is one. -/
theorem feasible_iff_positive {H D : ℕ} (hH : H ≤ 10) :
    W69Compact.Prefix (fun k => 2^k) (fun k => D*(k+1)*(2^k)^2) H ↔ 0 < D :=
  W96FiniteOrder.feasible_iff_positive_of_witness hH W96HorizonTen.prefix

end W96FiniteOptimum
