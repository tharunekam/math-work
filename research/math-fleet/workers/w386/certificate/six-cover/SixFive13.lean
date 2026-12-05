import SixBits
namespace W386SixCover
theorem fiveAt13 : ∀ b : Point, (13 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 13 b c d e = 0 := by decide +kernel
end W386SixCover
