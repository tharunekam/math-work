module
prelude
public import HeptagonBareGroup0
public import HeptagonBareGroup1
public import HeptagonBareGroup2
public import HeptagonBareGroup3
public import HeptagonBareGroup4
public import HeptagonBareGroup5
public section
namespace Erdos132.BareHeptagon
@[expose] def fullSignedTable : Bool := Bool.and (hblock0) (Bool.and (hblock1) (Bool.and (hblock2) (Bool.and (hblock3) (Bool.and (hblock4) (Bool.and (hblock5) (true))))))
theorem complete_axis_screen : Eq fullSignedTable true := both hblock0_ok (both hblock1_ok (both hblock2_ok (both hblock3_ok (both hblock4_ok (both hblock5_ok (Eq.refl true))))))
end Erdos132.BareHeptagon
#print axioms Erdos132.BareHeptagon.complete_axis_screen
