import SixBits
namespace W386SixCover
theorem fourAt3 : ∀ b : Point, (3 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 3 b c d = 0 := by decide +kernel
theorem fourAt4 : ∀ b : Point, (4 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 4 b c d = 0 := by decide +kernel
theorem fourAt5 : ∀ b : Point, (5 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 5 b c d = 0 := by decide +kernel
end W386SixCover
