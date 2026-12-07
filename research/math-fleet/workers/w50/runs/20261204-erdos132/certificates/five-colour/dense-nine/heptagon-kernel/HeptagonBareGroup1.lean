module
prelude
public import HeptagonBareData
public section
namespace Erdos132.BareHeptagon
theorem pass6 : Eq (audit a0 a2 a1 a2 (Signed.mk 1421 0)) true := rfl
theorem pass7 : Eq (audit a0 a2 a1 a3 (Signed.mk 49 0)) true := rfl
theorem pass8 : Eq (audit a0 a2 a2 a1 (Signed.mk 0 343)) true := rfl
theorem pass9 : Eq (audit a0 a2 a2 a3 (Signed.mk 49 0)) true := rfl
theorem pass10 : Eq (audit a0 a2 a3 a1 (Signed.mk 49 0)) true := rfl
theorem pass11 : Eq (audit a0 a2 a3 a2 (Signed.mk 392 0)) true := rfl
@[expose] def hblock1 : Bool := Bool.and (audit a0 a2 a1 a2 (Signed.mk 1421 0)) (Bool.and (audit a0 a2 a1 a3 (Signed.mk 49 0)) (Bool.and (audit a0 a2 a2 a1 (Signed.mk 0 343)) (Bool.and (audit a0 a2 a2 a3 (Signed.mk 49 0)) (Bool.and (audit a0 a2 a3 a1 (Signed.mk 49 0)) (Bool.and (audit a0 a2 a3 a2 (Signed.mk 392 0)) (true))))))
theorem hblock1_ok : Eq hblock1 true := both pass6 (both pass7 (both pass8 (both pass9 (both pass10 (both pass11 (Eq.refl true))))))
end Erdos132.BareHeptagon
#print axioms Erdos132.BareHeptagon.hblock1_ok
