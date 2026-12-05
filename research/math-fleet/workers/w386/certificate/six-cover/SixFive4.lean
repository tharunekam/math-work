import SixBits
namespace W386SixCover
theorem fiveAt4 : ∀ b : Point, (4 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 4 b c d e = 0 := by decide +kernel
end W386SixCover
