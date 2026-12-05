import SixBits
namespace W386SixCover
theorem fiveAt0 : ∀ b : Point, (0 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 0 b c d e = 0 := by decide +kernel
end W386SixCover
