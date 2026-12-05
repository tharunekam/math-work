import BoundaryTypes
namespace W386Boundary

theorem fiveAt9 : ∀ b : Point, (9 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 9 b c d e = 0 := by decide +kernel

theorem fiveAt10 : ∀ b : Point, (10 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 10 b c d e = 0 := by decide +kernel

theorem fiveAt11 : ∀ b : Point, (11 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 11 b c d e = 0 := by decide +kernel

end W386Boundary
