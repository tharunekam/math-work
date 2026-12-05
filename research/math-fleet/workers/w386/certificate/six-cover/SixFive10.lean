import SixBits
namespace W386SixCover
theorem fiveAt10 : ∀ b : Point, (10 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 10 b c d e = 0 := by decide +kernel
end W386SixCover
