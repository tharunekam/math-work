import SquareStripPrimesD00S000
import SquareStripPrimesD01S000
import SquareStripPrimesD09S000

namespace SunA154258.SquareCertificate
namespace LucasData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p4783267877 : Nat.Prime 4783267877 :=
  certified 4783267877 2 33 [2, 2, 211, 5667379]
    ⟨p2, p2, p211, p5667379⟩ (by decide +kernel)

theorem p663741563323 : Nat.Prime 663741563323 :=
  certified 663741563323 2 40 [2, 3, 110623593887]
    ⟨p2, p3, p110623593887⟩ (by decide +kernel)

theorem p1307669953969 : Nat.Prime 1307669953969 :=
  certified 1307669953969 17 41 [2, 2, 2, 2, 3, 3, 7, 1297291621]
    ⟨p2, p2, p2, p2, p3, p3, p7, p1297291621⟩ (by decide +kernel)

theorem p1924709894869 : Nat.Prime 1924709894869 :=
  certified 1924709894869 2 41 [2, 2, 3, 160392491239]
    ⟨p2, p2, p3, p160392491239⟩ (by decide +kernel)


end LucasData
end SunA154258.SquareCertificate
