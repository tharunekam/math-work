module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group02 : List Nat := [57236472349489369956295322968072,58653662304087732927526471311368,46372333000554991208799224209928,137810471641154549976508020655112,183992945141363772340141405344776,46361092073281692767926706349064]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 57236472349489369956295322968072 = true := by decide +kernel

private theorem row01 : chartTest 58653662304087732927526471311368 = true := by decide +kernel

private theorem row02 : chartTest 46372333000554991208799224209928 = true := by decide +kernel

private theorem row03 : chartTest 137810471641154549976508020655112 = true := by decide +kernel

private theorem row04 : chartTest 183992945141363772340141405344776 = true := by decide +kernel

private theorem row05 : chartTest 46361092073281692767926706349064 = true := by decide +kernel

theorem checked02 : group02.all chartTest = true := by
  simp only [group02,List.all_cons,List.all_nil,row00,row01,row02,row03,row04,row05,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked02
