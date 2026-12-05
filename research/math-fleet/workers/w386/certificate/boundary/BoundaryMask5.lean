import BoundaryTypes
namespace W386Boundary

theorem fiveOK : ∀ a b : Point, a < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad a b c d e = 0 := by decide +kernel

end W386Boundary
