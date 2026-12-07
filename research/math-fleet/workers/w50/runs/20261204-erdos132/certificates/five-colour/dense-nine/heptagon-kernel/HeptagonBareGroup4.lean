module
prelude
public import HeptagonBareData
public section
namespace Erdos132.BareHeptagon
theorem pass24 : Eq (audit a1 a3 a1 a2 (Signed.mk 49 0)) true := rfl
theorem pass25 : Eq (audit a1 a3 a1 a3 (Signed.mk 0 0)) true := rfl
theorem pass26 : Eq (audit a1 a3 a2 a1 (Signed.mk 49 0)) true := rfl
theorem pass27 : Eq (audit a1 a3 a2 a3 (Signed.mk 49 0)) true := rfl
theorem pass28 : Eq (audit a1 a3 a3 a1 (Signed.mk 49 0)) true := rfl
theorem pass29 : Eq (audit a1 a3 a3 a2 (Signed.mk 0 637)) true := rfl
@[expose] def hblock4 : Bool := Bool.and (audit a1 a3 a1 a2 (Signed.mk 49 0)) (Bool.and (audit a1 a3 a1 a3 (Signed.mk 0 0)) (Bool.and (audit a1 a3 a2 a1 (Signed.mk 49 0)) (Bool.and (audit a1 a3 a2 a3 (Signed.mk 49 0)) (Bool.and (audit a1 a3 a3 a1 (Signed.mk 49 0)) (Bool.and (audit a1 a3 a3 a2 (Signed.mk 0 637)) (true))))))
theorem hblock4_ok : Eq hblock4 true := both pass24 (both pass25 (both pass26 (both pass27 (both pass28 (both pass29 (Eq.refl true))))))
end Erdos132.BareHeptagon
#print axioms Erdos132.BareHeptagon.hblock4_ok
