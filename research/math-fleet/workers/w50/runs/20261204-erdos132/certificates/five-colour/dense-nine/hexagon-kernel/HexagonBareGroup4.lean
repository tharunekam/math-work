module
prelude
public import HexagonBareData
public section
namespace Erdos132.BareHexagon
theorem good135 : Eq (check p1 p3 p5) true := rfl
theorem good136 : Eq (check p1 p3 p6) true := rfl
theorem good145 : Eq (check p1 p4 p5) true := rfl
theorem good146 : Eq (check p1 p4 p6) true := rfl
theorem good156 : Eq (check p1 p5 p6) true := rfl
@[expose] def block4 : Bool := Bool.and (check p1 p3 p5) (Bool.and (check p1 p3 p6) (Bool.and (check p1 p4 p5) (Bool.and (check p1 p4 p6) (Bool.and (check p1 p5 p6) (true)))))
theorem block4_ok : Eq block4 true := both good135 (both good136 (both good145 (both good146 (both good156 (Eq.refl true)))))
end Erdos132.BareHexagon
#print axioms Erdos132.BareHexagon.block4_ok
