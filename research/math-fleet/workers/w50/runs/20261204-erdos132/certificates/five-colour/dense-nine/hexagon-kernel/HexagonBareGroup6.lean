module
prelude
public import HexagonBareData
public section
namespace Erdos132.BareHexagon
theorem good256 : Eq (check p2 p5 p6) true := rfl
theorem good345 : Eq (check p3 p4 p5) true := rfl
theorem good346 : Eq (check p3 p4 p6) true := rfl
theorem good356 : Eq (check p3 p5 p6) true := rfl
theorem good456 : Eq (check p4 p5 p6) true := rfl
@[expose] def block6 : Bool := Bool.and (check p2 p5 p6) (Bool.and (check p3 p4 p5) (Bool.and (check p3 p4 p6) (Bool.and (check p3 p5 p6) (Bool.and (check p4 p5 p6) (true)))))
theorem block6_ok : Eq block6 true := both good256 (both good345 (both good346 (both good356 (both good456 (Eq.refl true)))))
end Erdos132.BareHexagon
#print axioms Erdos132.BareHexagon.block6_ok
