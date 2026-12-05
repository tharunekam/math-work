import SixBits
namespace W386SixCover
theorem fiveAt9 : ∀ b : Point, (9 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 9 b c d e = 0 := by decide +kernel
end W386SixCover
