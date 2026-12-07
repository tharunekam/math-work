module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group00 : List Nat := [52870449829920495839587331997696,92718329774787241627111066734592,21035394240445741575039060124224,46363976277417032381306436879424,92718329741234759633180052751424,46363565545352441995876574798912]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 52870449829920495839587331997696 = true := by decide +kernel

private theorem row01 : chartTest 92718329774787241627111066734592 = true := by decide +kernel

private theorem row02 : chartTest 21035394240445741575039060124224 = true := by decide +kernel

private theorem row03 : chartTest 46363976277417032381306436879424 = true := by decide +kernel

private theorem row04 : chartTest 92718329741234759633180052751424 = true := by decide +kernel

private theorem row05 : chartTest 46363565545352441995876574798912 = true := by decide +kernel

theorem checked00 : group00.all chartTest = true := by
  simp only [group00,List.all_cons,List.all_nil,row00,row01,row02,row03,row04,row05,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked00
