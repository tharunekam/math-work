import SixBits
namespace W386SixCover
theorem fiveAt8 : ∀ b : Point, (8 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 8 b c d e = 0 := by decide +kernel
end W386SixCover
