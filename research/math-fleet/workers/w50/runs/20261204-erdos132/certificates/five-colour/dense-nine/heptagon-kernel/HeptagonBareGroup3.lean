module
prelude
public import HeptagonBareData
public section
namespace Erdos132.BareHeptagon
theorem pass18 : Eq (audit a1 a2 a1 a2 (Signed.mk 0 0)) true := rfl
theorem pass19 : Eq (audit a1 a2 a1 a3 (Signed.mk 49 0)) true := rfl
theorem pass20 : Eq (audit a1 a2 a2 a1 (Signed.mk 49 0)) true := rfl
theorem pass21 : Eq (audit a1 a2 a2 a3 (Signed.mk 49 0)) true := rfl
theorem pass22 : Eq (audit a1 a2 a3 a1 (Signed.mk 0 637)) true := rfl
theorem pass23 : Eq (audit a1 a2 a3 a2 (Signed.mk 49 0)) true := rfl
@[expose] def hblock3 : Bool := Bool.and (audit a1 a2 a1 a2 (Signed.mk 0 0)) (Bool.and (audit a1 a2 a1 a3 (Signed.mk 49 0)) (Bool.and (audit a1 a2 a2 a1 (Signed.mk 49 0)) (Bool.and (audit a1 a2 a2 a3 (Signed.mk 49 0)) (Bool.and (audit a1 a2 a3 a1 (Signed.mk 0 637)) (Bool.and (audit a1 a2 a3 a2 (Signed.mk 49 0)) (true))))))
theorem hblock3_ok : Eq hblock3 true := both pass18 (both pass19 (both pass20 (both pass21 (both pass22 (both pass23 (Eq.refl true))))))
end Erdos132.BareHeptagon
#print axioms Erdos132.BareHeptagon.hblock3_ok
