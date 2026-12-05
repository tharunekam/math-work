prelude
import CapRoot0
import CapRoot1
import CapRoot2
import CapRoot3
import CapRoot4
import CapRoot5
import CapRoot6
import CapRoot7
import CapRoot8
import CapRoot9
import CapRoot10
import CapRoot11
set_option Elab.async false
set_option maxHeartbeats 15000000
set_option maxRecDepth 40000
namespace W247.FourDirectionCap
theorem allRootPlanesSteiner : rootGroups.all (fun rows => rows.all goodRootBlock) = true := by
  simp [rootGroups, goodRootGroup0, goodRootGroup1, goodRootGroup2, goodRootGroup3, goodRootGroup4, goodRootGroup5, goodRootGroup6, goodRootGroup7, goodRootGroup8, goodRootGroup9, goodRootGroup10, goodRootGroup11]
theorem countAndSeparation :
    rootBlocks.length = 111 ∧ separatedRootBlocks rootBlocks = true ∧
    exteriorPlanes.length = 8 ∧ separatedExteriorPlanes exteriorPlanes = true := by decide +kernel
theorem eightExteriorPlanesSteiner :
    exteriorPlanes.all goodPlane = true ∧
    exteriorPlanes.all (fun points => !(points.contains 0)) = true ∧
    exteriorPlanes.all rootedExteriorLines = true := by decide +kernel
theorem exactlyFourCommonDirections :
    (List.range 66).filter (fun d => exteriorPlanes.all (fun p => meetsRay p d)) = [0, 1, 2, 3] := by decide +kernel
theorem allEightEvenWords :
    exteriorPlanes.map endpointWord = [0, 3, 5, 6, 9, 10, 12, 15] := by decide +kernel
theorem fourCompleteRootPencils :
    (List.range 4).all (fun d => (rootBlocks.filter (fun B => B.contains d)).length == 13) = true := by decide +kernel
#print axioms fourCompleteRootPencils
#print axioms allRootPlanesSteiner
#print axioms countAndSeparation
#print axioms eightExteriorPlanesSteiner
#print axioms exactlyFourCommonDirections
#print axioms allEightEvenWords
end W247.FourDirectionCap
