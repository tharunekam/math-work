import SixBits
namespace W386SixCover
theorem fiveAt3 : ∀ b : Point, (3 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 3 b c d e = 0 := by decide +kernel
end W386SixCover
