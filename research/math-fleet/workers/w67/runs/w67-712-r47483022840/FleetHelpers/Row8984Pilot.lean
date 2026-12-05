import FleetHelpers.Row8984
namespace FleetHelpers.Row8984
set_option maxRecDepth 10000
set_option maxHeartbeats 0
def rays00 : I → I → ℤ := ![![1, 0, 0, 1, 1, 0], ![0, 1, 0, 1, 1, 0], ![0, 0, 1, 1, 1, 0], ![0, 0, 1, 1, 0, 1], ![0, 0, 1, 0, 1, 1], ![0, 0, 0, 1, 1, 1]]
theorem chamber00 : ∀ a b c, 0 ≤ contract (rays00 a) (rays00 b) (rays00 c) := by decide +kernel
end FleetHelpers.Row8984
