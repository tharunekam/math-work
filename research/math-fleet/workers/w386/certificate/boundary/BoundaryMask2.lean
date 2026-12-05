import BoundaryTypes
namespace W386Boundary

theorem pairOK : ∀ a b : Point, a < b → pairBad a b = 0 := by decide +kernel

end W386Boundary
