import SixBits
namespace W386SixCover

theorem pairOK : ∀ a b : Point, a < b → pairBad a b = 0 := by decide +kernel

end W386SixCover
