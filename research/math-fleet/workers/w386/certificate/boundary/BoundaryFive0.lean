import BoundaryTypes
namespace W386Boundary

theorem fiveAt0 : ∀ b : Point, (0 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 0 b c d e = 0 := by decide +kernel

theorem fiveAt1 : ∀ b : Point, (1 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 1 b c d e = 0 := by decide +kernel

theorem fiveAt2 : ∀ b : Point, (2 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 2 b c d e = 0 := by decide +kernel

end W386Boundary
