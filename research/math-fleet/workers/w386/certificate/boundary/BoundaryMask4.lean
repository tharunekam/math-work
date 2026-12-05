import BoundaryTypes
namespace W386Boundary

theorem fourOK : ∀ a b : Point, a < b → ∀ c : Point, b < c → ∀ d : Point, c < d → fourBad a b c d = 0 := by decide +kernel

end W386Boundary
