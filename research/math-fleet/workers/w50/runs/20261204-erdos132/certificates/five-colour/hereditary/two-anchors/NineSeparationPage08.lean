module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group08 : List Nat := [185436380890778860339773758387848,185435400329314451973839227209352,4198712810225921821793896072,139789490962553980720202301654664,180354945499353647895734573680264,92709642096881647816674277443208]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 185436380890778860339773758387848 = true := by decide +kernel

private theorem row01 : chartTest 185435400329314451973839227209352 = true := by decide +kernel

private theorem row02 : chartTest 4198712810225921821793896072 = true := by decide +kernel

private theorem row03 : chartTest 139789490962553980720202301654664 = true := by decide +kernel

private theorem row04 : chartTest 180354945499353647895734573680264 = true := by decide +kernel

private theorem row05 : chartTest 92709642096881647816674277443208 = true := by decide +kernel

theorem checked08 : group08.all chartTest = true := by
  simp only [group08,List.all_cons,List.all_nil,row00,row01,row02,row03,row04,row05,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked08
