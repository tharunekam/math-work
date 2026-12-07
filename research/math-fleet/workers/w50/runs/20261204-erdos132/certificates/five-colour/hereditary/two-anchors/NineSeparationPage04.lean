module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group04 : List Nat := [93977332036701039931138440279112,139069459395950582369593885536392,102879221065129677047741971247240,139077980198263998965527618359944,92858201515120743267494919680648,2524257331302028375631409800]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 93977332036701039931138440279112 = true := by decide +kernel

private theorem row01 : chartTest 139069459395950582369593885536392 = true := by decide +kernel

private theorem row02 : chartTest 102879221065129677047741971247240 = true := by decide +kernel

private theorem row03 : chartTest 139077980198263998965527618359944 = true := by decide +kernel

private theorem row04 : chartTest 92858201515120743267494919680648 = true := by decide +kernel

private theorem row05 : chartTest 2524257331302028375631409800 = true := by decide +kernel

theorem checked04 : group04.all chartTest = true := by
  simp only [group04,List.all_cons,List.all_nil,row00,row01,row02,row03,row04,row05,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked04
