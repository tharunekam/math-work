import SixBits
namespace W386SixCover
theorem fiveAt1 : ∀ b : Point, (1 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 1 b c d e = 0 := by decide +kernel
end W386SixCover
