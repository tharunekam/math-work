module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group09 : List Nat := [185424238446864519651888112191112,92717074602309054448549024089736,45745779654962710557156311156360]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 185424238446864519651888112191112 = true := by decide +kernel

private theorem row01 : chartTest 92717074602309054448549024089736 = true := by decide +kernel

private theorem row02 : chartTest 45745779654962710557156311156360 = true := by decide +kernel

theorem checked09 : group09.all chartTest = true := by
  simp only [group09,List.all_cons,List.all_nil,row00,row01,row02,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked09
