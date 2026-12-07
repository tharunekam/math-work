import SquareStripPrimesD00S000
import SquareStripPrimesD01S000
import SquareStripPrimesD08S000

namespace SunA154258.SquareCertificate
namespace LucasData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p5667379 : Nat.Prime 5667379 :=
  certified 5667379 7 23 [2, 3, 944563]
    ⟨p2, p3, p944563⟩ (by decide +kernel)

theorem p1297291621 : Nat.Prime 1297291621 :=
  certified 1297291621 2 31 [2, 2, 3, 5, 21621527]
    ⟨p2, p2, p3, p5, p21621527⟩ (by decide +kernel)

theorem p110623593887 : Nat.Prime 110623593887 :=
  certified 110623593887 5 37 [2, 13, 4254753611]
    ⟨p2, p13, p4254753611⟩ (by decide +kernel)

theorem p160392491239 : Nat.Prime 160392491239 :=
  certified 160392491239 3 38 [2, 3, 7, 3818868839]
    ⟨p2, p3, p7, p3818868839⟩ (by decide +kernel)

theorem p1265826951509 : Nat.Prime 1265826951509 :=
  certified 1265826951509 2 41 [2, 2, 7, 7, 19, 31, 10964857]
    ⟨p2, p2, p7, p7, p19, p31, p10964857⟩ (by decide +kernel)

theorem p1348854129839 : Nat.Prime 1348854129839 :=
  certified 1348854129839 13 41 [2, 277, 2434754747]
    ⟨p2, p277, p2434754747⟩ (by decide +kernel)

theorem p1405041533737 : Nat.Prime 1405041533737 :=
  certified 1405041533737 5 41 [2, 2, 2, 3, 58543397239]
    ⟨p2, p2, p2, p3, p58543397239⟩ (by decide +kernel)

theorem p1642563115537 : Nat.Prime 1642563115537 :=
  certified 1642563115537 5 41 [2, 2, 2, 2, 3, 7, 23, 212546987]
    ⟨p2, p2, p2, p2, p3, p7, p23, p212546987⟩ (by decide +kernel)

theorem p1846084355183 : Nat.Prime 1846084355183 :=
  certified 1846084355183 5 41 [2, 137, 6737534143]
    ⟨p2, p137, p6737534143⟩ (by decide +kernel)

theorem p1966551669097 : Nat.Prime 1966551669097 :=
  certified 1966551669097 5 41 [2, 2, 2, 3, 7, 31, 41, 9209807]
    ⟨p2, p2, p2, p3, p7, p31, p41, p9209807⟩ (by decide +kernel)


end LucasData
end SunA154258.SquareCertificate
