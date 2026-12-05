import BridgeStandalone
import PhantomSound

namespace OMA.W95.SimplePart

def primesBelow (C : OMA.W95.SimplePart 167772161) (l : ℕ) : Finset ℕ :=
  C.primes.filter (· < l)

structure State (C : OMA.W95.SimplePart 167772161) (rs : List ℕ) (n d l : ℕ) : Prop where
  nodup : rs.Nodup
  rootset : rs.toFinset = roots (primesBelow C l)
  num : n = ∏ p ∈ primesBelow C l, (p+1)
  den : d = ∏ p ∈ primesBelow C l, p
end OMA.W95.SimplePart
