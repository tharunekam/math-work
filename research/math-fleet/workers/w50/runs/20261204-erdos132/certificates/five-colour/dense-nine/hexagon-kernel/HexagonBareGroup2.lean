module
prelude
public import HexagonBareData
public section
namespace Erdos132.BareHexagon
theorem good035 : Eq (check p0 p3 p5) true := rfl
theorem good036 : Eq (check p0 p3 p6) true := rfl
theorem good045 : Eq (check p0 p4 p5) true := rfl
theorem good046 : Eq (check p0 p4 p6) true := rfl
theorem good056 : Eq (check p0 p5 p6) true := rfl
@[expose] def block2 : Bool := Bool.and (check p0 p3 p5) (Bool.and (check p0 p3 p6) (Bool.and (check p0 p4 p5) (Bool.and (check p0 p4 p6) (Bool.and (check p0 p5 p6) (true)))))
theorem block2_ok : Eq block2 true := both good035 (both good036 (both good045 (both good046 (both good056 (Eq.refl true)))))
end Erdos132.BareHexagon
#print axioms Erdos132.BareHexagon.block2_ok
