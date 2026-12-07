module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group05 : List Nat := [139075638801387657701195619578504,185437906545286744742735754932872,185414332501767201664379808002696,185187861361517438874258795762824,173197879435752235441705068897416,185435391885486204586073216562312]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 139075638801387657701195619578504 = true := by decide +kernel

private theorem row01 : chartTest 185437906545286744742735754932872 = true := by decide +kernel

private theorem row02 : chartTest 185414332501767201664379808002696 = true := by decide +kernel

private theorem row03 : chartTest 185187861361517438874258795762824 = true := by decide +kernel

private theorem row04 : chartTest 173197879435752235441705068897416 = true := by decide +kernel

private theorem row05 : chartTest 185435391885486204586073216562312 = true := by decide +kernel

theorem checked05 : group05.all chartTest = true := by
  simp only [group05,List.all_cons,List.all_nil,row00,row01,row02,row03,row04,row05,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked05
