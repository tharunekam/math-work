import SquarePlatformRamsey
import ApexPlatformRamsey

namespace Ramsey552.SquarePlatformRamsey
open SimpleGraph
/-- Parsons's universal upper bound, using the integer square root. -/
theorem parsons {m : Nat} (large : 2≤m) :
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin m))≤m+(m-1).sqrt+2 :=
  SquareRamseyWitness.universal_from_squares
    (fun n => graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)))
    (fun h => ApexPlatformRamsey.upper h) (fun h => upper h) large

#print axioms parsons
end Ramsey552.SquarePlatformRamsey
