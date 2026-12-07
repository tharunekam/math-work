module
prelude
public import HeptagonBareData
public section
namespace Erdos132.BareHeptagon
theorem pass0 : Eq (audit a0 a1 a1 a2 (Signed.mk 49 0)) true := rfl
theorem pass1 : Eq (audit a0 a1 a1 a3 (Signed.mk 0 343)) true := rfl
theorem pass2 : Eq (audit a0 a1 a2 a1 (Signed.mk 392 0)) true := rfl
theorem pass3 : Eq (audit a0 a1 a2 a3 (Signed.mk 49 0)) true := rfl
theorem pass4 : Eq (audit a0 a1 a3 a1 (Signed.mk 1421 0)) true := rfl
theorem pass5 : Eq (audit a0 a1 a3 a2 (Signed.mk 49 0)) true := rfl
@[expose] def hblock0 : Bool := Bool.and (audit a0 a1 a1 a2 (Signed.mk 49 0)) (Bool.and (audit a0 a1 a1 a3 (Signed.mk 0 343)) (Bool.and (audit a0 a1 a2 a1 (Signed.mk 392 0)) (Bool.and (audit a0 a1 a2 a3 (Signed.mk 49 0)) (Bool.and (audit a0 a1 a3 a1 (Signed.mk 1421 0)) (Bool.and (audit a0 a1 a3 a2 (Signed.mk 49 0)) (true))))))
theorem hblock0_ok : Eq hblock0 true := both pass0 (both pass1 (both pass2 (both pass3 (both pass4 (both pass5 (Eq.refl true))))))
end Erdos132.BareHeptagon
#print axioms Erdos132.BareHeptagon.hblock0_ok
