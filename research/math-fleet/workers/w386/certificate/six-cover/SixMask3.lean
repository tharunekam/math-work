import SixBits
namespace W386SixCover

theorem threeOK : ∀ a b : Point, a < b → ∀ c : Point, b < c → threeBad a b c = 0 := by decide +kernel

end W386SixCover
