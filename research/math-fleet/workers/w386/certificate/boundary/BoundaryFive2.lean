import BoundaryTypes
namespace W386Boundary

theorem fiveAt6 : ∀ b : Point, (6 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 6 b c d e = 0 := by decide +kernel

theorem fiveAt7 : ∀ b : Point, (7 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 7 b c d e = 0 := by decide +kernel

theorem fiveAt8 : ∀ b : Point, (8 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 8 b c d e = 0 := by decide +kernel

end W386Boundary
