import SixBits
namespace W386SixCover
theorem fiveAt14 : ∀ b : Point, (14 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 14 b c d e = 0 := by decide +kernel
end W386SixCover
