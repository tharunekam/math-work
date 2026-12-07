module
prelude
public import HexagonBareData
public section
namespace Erdos132.BareHexagon
theorem good023 : Eq (check p0 p2 p3) true := rfl
theorem good024 : Eq (check p0 p2 p4) true := rfl
theorem good025 : Eq (check p0 p2 p5) true := rfl
theorem good026 : Eq (check p0 p2 p6) true := rfl
theorem good034 : Eq (check p0 p3 p4) true := rfl
@[expose] def block1 : Bool := Bool.and (check p0 p2 p3) (Bool.and (check p0 p2 p4) (Bool.and (check p0 p2 p5) (Bool.and (check p0 p2 p6) (Bool.and (check p0 p3 p4) (true)))))
theorem block1_ok : Eq block1 true := both good023 (both good024 (both good025 (both good026 (both good034 (Eq.refl true)))))
end Erdos132.BareHexagon
#print axioms Erdos132.BareHexagon.block1_ok
