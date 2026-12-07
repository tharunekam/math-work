module
prelude
public import HexagonBareData
public section
namespace Erdos132.BareHexagon
theorem good123 : Eq (check p1 p2 p3) true := rfl
theorem good124 : Eq (check p1 p2 p4) true := rfl
theorem good125 : Eq (check p1 p2 p5) true := rfl
theorem good126 : Eq (check p1 p2 p6) true := rfl
theorem good134 : Eq (check p1 p3 p4) true := rfl
@[expose] def block3 : Bool := Bool.and (check p1 p2 p3) (Bool.and (check p1 p2 p4) (Bool.and (check p1 p2 p5) (Bool.and (check p1 p2 p6) (Bool.and (check p1 p3 p4) (true)))))
theorem block3_ok : Eq block3 true := both good123 (both good124 (both good125 (both good126 (both good134 (Eq.refl true)))))
end Erdos132.BareHexagon
#print axioms Erdos132.BareHexagon.block3_ok
