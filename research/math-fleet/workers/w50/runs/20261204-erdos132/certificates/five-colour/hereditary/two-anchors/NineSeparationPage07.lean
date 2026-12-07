module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group07 : List Nat := [185098345820542454143681874237064,237745544938719100392834934408,39624206753497685065990547080,2536626343873462666665588303496,93353417234936992235872598931080,24798092092942758555810870920]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 185098345820542454143681874237064 = true := by decide +kernel

private theorem row01 : chartTest 237745544938719100392834934408 = true := by decide +kernel

private theorem row02 : chartTest 39624206753497685065990547080 = true := by decide +kernel

private theorem row03 : chartTest 2536626343873462666665588303496 = true := by decide +kernel

private theorem row04 : chartTest 93353417234936992235872598931080 = true := by decide +kernel

private theorem row05 : chartTest 24798092092942758555810870920 = true := by decide +kernel

theorem checked07 : group07.all chartTest = true := by
  simp only [group07,List.all_cons,List.all_nil,row00,row01,row02,row03,row04,row05,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked07
