import SixBits
namespace W386SixCover
theorem fiveAt11 : ∀ b : Point, (11 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 11 b c d e = 0 := by decide +kernel
end W386SixCover
