import SixBits
namespace W386SixCover
theorem fourAt0 : ∀ b : Point, (0 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 0 b c d = 0 := by decide +kernel
theorem fourAt1 : ∀ b : Point, (1 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 1 b c d = 0 := by decide +kernel
theorem fourAt2 : ∀ b : Point, (2 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 2 b c d = 0 := by decide +kernel
end W386SixCover
