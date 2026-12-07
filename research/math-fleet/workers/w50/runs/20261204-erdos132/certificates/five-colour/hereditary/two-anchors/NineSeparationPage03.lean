module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group03 : List Nat := [139080636855325854200986445296648,3781540849000850093236819016,138445556949591924912716975481928,185434143688668082668307338863688,182869124752815531319271350969416,93967734676843359510260315894856]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 139080636855325854200986445296648 = true := by decide +kernel

private theorem row01 : chartTest 3781540849000850093236819016 = true := by decide +kernel

private theorem row02 : chartTest 138445556949591924912716975481928 = true := by decide +kernel

private theorem row03 : chartTest 185434143688668082668307338863688 = true := by decide +kernel

private theorem row04 : chartTest 182869124752815531319271350969416 = true := by decide +kernel

private theorem row05 : chartTest 93967734676843359510260315894856 = true := by decide +kernel

theorem checked03 : group03.all chartTest = true := by
  simp only [group03,List.all_cons,List.all_nil,row00,row01,row02,row03,row04,row05,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked03
