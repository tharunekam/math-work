import PlanarBits
namespace W386Planar

theorem pairOK : ∀ a b : Point, a < b → pairBad a b = 0 := by decide +kernel

end W386Planar
