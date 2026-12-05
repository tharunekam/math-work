import SixBits
namespace W386SixCover
theorem fiveAt2 : ∀ b : Point, (2 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 2 b c d e = 0 := by decide +kernel
end W386SixCover
