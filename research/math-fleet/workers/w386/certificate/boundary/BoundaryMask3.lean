import BoundaryTypes
namespace W386Boundary

theorem threeOK : ∀ a b : Point, a < b → ∀ c : Point, b < c → threeBad a b c = 0 := by decide +kernel

end W386Boundary
