module
prelude
public import HexagonBareGroup0
public import HexagonBareGroup1
public import HexagonBareGroup2
public import HexagonBareGroup3
public import HexagonBareGroup4
public import HexagonBareGroup5
public import HexagonBareGroup6
public section
namespace Erdos132.BareHexagon
@[expose] def allTrimmed : Bool := Bool.and (block0) (Bool.and (block1) (Bool.and (block2) (Bool.and (block3) (Bool.and (block4) (Bool.and (block5) (Bool.and (block6) (true)))))))
theorem complete_chart : Eq allTrimmed true := both block0_ok (both block1_ok (both block2_ok (both block3_ok (both block4_ok (both block5_ok (both block6_ok (Eq.refl true)))))))
end Erdos132.BareHexagon
#print axioms Erdos132.BareHexagon.complete_chart
