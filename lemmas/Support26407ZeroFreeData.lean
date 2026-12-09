prelude
import Repeated41TailRows

namespace Support26407ZeroFree

/-- Universal anchor-free in-box survivors above the physical outside floor.
The order is the ascending search order. -/
def freeRoots : List Nat :=
  [41983, 53791, 131071, 524287,
   671743, 10747903, 13770751, 90424351,
   2147483647, 7414796863, 1481512583167, 9728213485567,
   12464273528383, 38912853942271, 231034880786431, 1309527737575843,
   3696558092582911, 18944860224487423, 46161896180547583, 5363825613110657023,
   163212338941487218687, 274359941760640014614527]

theorem freeRoots_distinct : freeRoots.Nodup := by decide +kernel
theorem freeRoots_length : freeRoots.length = 22 := by decide +kernel

end Support26407ZeroFree
