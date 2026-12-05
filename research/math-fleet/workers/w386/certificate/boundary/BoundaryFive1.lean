import BoundaryTypes
namespace W386Boundary

theorem fiveAt3 : ∀ b : Point, (3 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 3 b c d e = 0 := by decide +kernel

theorem fiveAt4 : ∀ b : Point, (4 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 4 b c d e = 0 := by decide +kernel

theorem fiveAt5 : ∀ b : Point, (5 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 5 b c d e = 0 := by decide +kernel

end W386Boundary
