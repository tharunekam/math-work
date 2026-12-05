import SixBits
namespace W386SixCover
theorem fourAt6 : ∀ b : Point, (6 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 6 b c d = 0 := by decide +kernel
theorem fourAt7 : ∀ b : Point, (7 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 7 b c d = 0 := by decide +kernel
theorem fourAt8 : ∀ b : Point, (8 : Point) < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad 8 b c d = 0 := by decide +kernel
end W386SixCover
