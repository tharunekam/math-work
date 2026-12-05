import RamseyThreshold
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

/-! The statement on the exact Ramsey number used in formal-conjectures. -/
namespace Ramsey552.PlatformRamsey
open SimpleGraph

theorem threshold_eq (m : Nat) : RamseyThreshold.threshold m =
    graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin m)) := rfl

theorem prime_bound {m p : Nat} (hp : TruncatedOrders.Prime p)
    (large : 6≤m.sqrt) (above : m.sqrt+2≤p) (near : p≤2*m.sqrt) :
    m+m.sqrt≤graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin m))+
      (p-m.sqrt)+1 := by
  rw [← threshold_eq]
  exact RamseyThreshold.prime_bound hp large above near

#print axioms prime_bound
end Ramsey552.PlatformRamsey
