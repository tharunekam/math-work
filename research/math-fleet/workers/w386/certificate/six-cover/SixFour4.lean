import SixBits
namespace W386SixCover
theorem fourAt12 : ∀ b : Point, (12 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 12 b c d = 0 := by decide +kernel
theorem fourAt13 : ∀ b : Point, (13 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 13 b c d = 0 := by decide +kernel
theorem fourAt14 : ∀ b : Point, (14 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 14 b c d = 0 := by decide +kernel
end W386SixCover
