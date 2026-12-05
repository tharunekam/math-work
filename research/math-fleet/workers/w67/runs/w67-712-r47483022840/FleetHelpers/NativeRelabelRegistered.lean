import FleetHelpers.NativeRelabelRow
import FleetHelpers.WordRelabelFinite

namespace FleetHelpers.NativeRelabelRow

open FleetHelpers.WordRelabel FleetHelpers.MaskFamilies FleetHelpers.RegisteredLinks

/-- Replay the native nonidentity map from the 135-edge parent to the registered
174-edge target, using genuine finite vertex families and the exact native word. -/
theorem registered :
    Function.Bijective (permFn 12 (permutation 13 word)) ∧
    relabel (permFn 12 (permutation 13 word)) (extend (family 12 old) (pairFamily 12 link)) =
      family 13 target :=
  FleetHelpers.WordRelabelFinite.registered_relabel 12 old link target word checked

#print axioms registered
end FleetHelpers.NativeRelabelRow
