module
prelude
public import HeptagonBareData
public section
namespace Erdos132.BareHeptagon
theorem pass12 : Eq (audit a0 a3 a1 a2 (Signed.mk 49 0)) true := rfl
theorem pass13 : Eq (audit a0 a3 a1 a3 (Signed.mk 392 0)) true := rfl
theorem pass14 : Eq (audit a0 a3 a2 a1 (Signed.mk 49 0)) true := rfl
theorem pass15 : Eq (audit a0 a3 a2 a3 (Signed.mk 1421 0)) true := rfl
theorem pass16 : Eq (audit a0 a3 a3 a1 (Signed.mk 49 0)) true := rfl
theorem pass17 : Eq (audit a0 a3 a3 a2 (Signed.mk 0 343)) true := rfl
@[expose] def hblock2 : Bool := Bool.and (audit a0 a3 a1 a2 (Signed.mk 49 0)) (Bool.and (audit a0 a3 a1 a3 (Signed.mk 392 0)) (Bool.and (audit a0 a3 a2 a1 (Signed.mk 49 0)) (Bool.and (audit a0 a3 a2 a3 (Signed.mk 1421 0)) (Bool.and (audit a0 a3 a3 a1 (Signed.mk 49 0)) (Bool.and (audit a0 a3 a3 a2 (Signed.mk 0 343)) (true))))))
theorem hblock2_ok : Eq hblock2 true := both pass12 (both pass13 (both pass14 (both pass15 (both pass16 (both pass17 (Eq.refl true))))))
end Erdos132.BareHeptagon
#print axioms Erdos132.BareHeptagon.hblock2_ok
