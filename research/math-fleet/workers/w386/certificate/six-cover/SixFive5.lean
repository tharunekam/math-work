import SixBits
namespace W386SixCover
theorem fiveAt5 : ∀ b : Point, (5 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 5 b c d e = 0 := by decide +kernel
end W386SixCover
