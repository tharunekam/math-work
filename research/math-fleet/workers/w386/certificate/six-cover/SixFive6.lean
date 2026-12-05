import SixBits
namespace W386SixCover
theorem fiveAt6 : ∀ b : Point, (6 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → ∀ e : Point, d < e → fiveBad 6 b c d e = 0 := by decide +kernel
end W386SixCover
