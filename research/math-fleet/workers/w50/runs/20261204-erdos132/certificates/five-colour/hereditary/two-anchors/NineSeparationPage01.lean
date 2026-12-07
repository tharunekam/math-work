module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group01 : List Nat := [93969940729257786583627051410496,1307274957523660480161428382784,96384218104893939958282256430144,10883976806207107429168765547584,45728443746724919557153079538752,185269379844051712708286624674880]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 93969940729257786583627051410496 = true := by decide +kernel

private theorem row01 : chartTest 1307274957523660480161428382784 = true := by decide +kernel

private theorem row02 : chartTest 96384218104893939958282256430144 = true := by decide +kernel

private theorem row03 : chartTest 10883976806207107429168765547584 = true := by decide +kernel

private theorem row04 : chartTest 45728443746724919557153079538752 = true := by decide +kernel

private theorem row05 : chartTest 185269379844051712708286624674880 = true := by decide +kernel

theorem checked01 : group01.all chartTest = true := by
  simp only [group01,List.all_cons,List.all_nil,row00,row01,row02,row03,row04,row05,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked01
