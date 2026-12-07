module
prelude
public import HexagonBareData
public section
namespace Erdos132.BareHexagon
theorem good234 : Eq (check p2 p3 p4) true := rfl
theorem good235 : Eq (check p2 p3 p5) true := rfl
theorem good236 : Eq (check p2 p3 p6) true := rfl
theorem good245 : Eq (check p2 p4 p5) true := rfl
theorem good246 : Eq (check p2 p4 p6) true := rfl
@[expose] def block5 : Bool := Bool.and (check p2 p3 p4) (Bool.and (check p2 p3 p5) (Bool.and (check p2 p3 p6) (Bool.and (check p2 p4 p5) (Bool.and (check p2 p4 p6) (true)))))
theorem block5_ok : Eq block5 true := both good234 (both good235 (both good236 (both good245 (both good246 (Eq.refl true)))))
end Erdos132.BareHexagon
#print axioms Erdos132.BareHexagon.block5_ok
