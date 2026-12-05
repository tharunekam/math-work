import SixBits
namespace W386SixCover
theorem fiveAt12 : ∀ b : Point, (12 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 12 b c d e = 0 := by decide +kernel
end W386SixCover
