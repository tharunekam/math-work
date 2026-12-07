module
prelude
public import NineSeparationCore
@[expose] public section

namespace Erdos132.FiveColourAnchor.NineSeparation

def group06 : List Nat := [46379605025377648679459509843080,138455460782164493756086234756232,139089300882702031643446163801736,46362310397783156680133360748168,139047965257282038599851054995080,184161575800830292510282659960456]

set_option maxRecDepth 12000
set_option maxHeartbeats 0

private theorem row00 : chartTest 46379605025377648679459509843080 = true := by decide +kernel

private theorem row01 : chartTest 138455460782164493756086234756232 = true := by decide +kernel

private theorem row02 : chartTest 139089300882702031643446163801736 = true := by decide +kernel

private theorem row03 : chartTest 46362310397783156680133360748168 = true := by decide +kernel

private theorem row04 : chartTest 139047965257282038599851054995080 = true := by decide +kernel

private theorem row05 : chartTest 184161575800830292510282659960456 = true := by decide +kernel

theorem checked06 : group06.all chartTest = true := by
  simp only [group06,List.all_cons,List.all_nil,row00,row01,row02,row03,row04,row05,Bool.true_and]

end Erdos132.FiveColourAnchor.NineSeparation
#print axioms Erdos132.FiveColourAnchor.NineSeparation.checked06
