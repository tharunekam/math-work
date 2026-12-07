import SquareAdjacentStripPrimesD00S000
import SquareAdjacentStripPrimesD09S000

namespace SunA154258.SquareCertificate
namespace AdjacentData

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem p88055220901 : Nat.Prime 88055220901 :=
  certified 88055220901 14 37 [2, 2, 3, 5, 5, 293517403]
    ⟨p2, p2, p3, p5, p5, p293517403⟩ (by decide +kernel)

theorem p326412826903 : Nat.Prime 326412826903 :=
  certified 326412826903 6 39 [2, 3, 3, 18134045939]
    ⟨p2, p3, p3, p18134045939⟩ (by decide +kernel)

theorem p1798863039469 : Nat.Prime 1798863039469 :=
  certified 1798863039469 6 41 [2, 2, 3, 3, 11, 4542583433]
    ⟨p2, p2, p3, p3, p11, p4542583433⟩ (by decide +kernel)


end AdjacentData
end SunA154258.SquareCertificate
