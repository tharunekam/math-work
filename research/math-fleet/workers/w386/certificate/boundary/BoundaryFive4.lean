import BoundaryTypes
namespace W386Boundary

theorem fiveAt12 : ∀ b : Point, (12 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 12 b c d e = 0 := by decide +kernel

theorem fiveAt13 : ∀ b : Point, (13 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 13 b c d e = 0 := by decide +kernel

theorem fiveAt14 : ∀ b : Point, (14 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 14 b c d e = 0 := by decide +kernel

end W386Boundary
