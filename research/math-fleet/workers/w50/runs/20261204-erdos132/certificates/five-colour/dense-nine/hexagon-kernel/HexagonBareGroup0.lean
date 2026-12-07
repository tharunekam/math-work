module
prelude
public import HexagonBareData
public section
namespace Erdos132.BareHexagon
theorem good012 : Eq (check p0 p1 p2) true := rfl
theorem good013 : Eq (check p0 p1 p3) true := rfl
theorem good014 : Eq (check p0 p1 p4) true := rfl
theorem good015 : Eq (check p0 p1 p5) true := rfl
theorem good016 : Eq (check p0 p1 p6) true := rfl
@[expose] def block0 : Bool := Bool.and (check p0 p1 p2) (Bool.and (check p0 p1 p3) (Bool.and (check p0 p1 p4) (Bool.and (check p0 p1 p5) (Bool.and (check p0 p1 p6) (true)))))
theorem block0_ok : Eq block0 true := both good012 (both good013 (both good014 (both good015 (both good016 (Eq.refl true)))))
end Erdos132.BareHexagon
#print axioms Erdos132.BareHexagon.block0_ok
