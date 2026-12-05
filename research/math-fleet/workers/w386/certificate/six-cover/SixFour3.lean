import SixBits
namespace W386SixCover
theorem fourAt9 : ∀ b : Point, (9 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 9 b c d = 0 := by decide +kernel
theorem fourAt10 : ∀ b : Point, (10 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 10 b c d = 0 := by decide +kernel
theorem fourAt11 : ∀ b : Point, (11 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 11 b c d = 0 := by decide +kernel
end W386SixCover
