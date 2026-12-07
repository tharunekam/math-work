module
prelude
public import HeptagonBareData
public section
namespace Erdos132.BareHeptagon
theorem pass30 : Eq (audit a2 a3 a1 a2 (Signed.mk 0 637)) true := rfl
theorem pass31 : Eq (audit a2 a3 a1 a3 (Signed.mk 49 0)) true := rfl
theorem pass32 : Eq (audit a2 a3 a2 a1 (Signed.mk 49 0)) true := rfl
theorem pass33 : Eq (audit a2 a3 a2 a3 (Signed.mk 0 0)) true := rfl
theorem pass34 : Eq (audit a2 a3 a3 a1 (Signed.mk 49 0)) true := rfl
theorem pass35 : Eq (audit a2 a3 a3 a2 (Signed.mk 49 0)) true := rfl
@[expose] def hblock5 : Bool := Bool.and (audit a2 a3 a1 a2 (Signed.mk 0 637)) (Bool.and (audit a2 a3 a1 a3 (Signed.mk 49 0)) (Bool.and (audit a2 a3 a2 a1 (Signed.mk 49 0)) (Bool.and (audit a2 a3 a2 a3 (Signed.mk 0 0)) (Bool.and (audit a2 a3 a3 a1 (Signed.mk 49 0)) (Bool.and (audit a2 a3 a3 a2 (Signed.mk 49 0)) (true))))))
theorem hblock5_ok : Eq hblock5 true := both pass30 (both pass31 (both pass32 (both pass33 (both pass34 (both pass35 (Eq.refl true))))))
end Erdos132.BareHeptagon
#print axioms Erdos132.BareHeptagon.hblock5_ok
