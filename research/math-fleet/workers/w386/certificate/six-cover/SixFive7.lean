import SixBits
namespace W386SixCover
theorem fiveAt7 : ∀ b : Point, (7 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 7 b c d e = 0 := by decide +kernel
end W386SixCover
