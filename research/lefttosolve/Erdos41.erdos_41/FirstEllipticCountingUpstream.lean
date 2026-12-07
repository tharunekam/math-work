module
prelude
public import FirstEllipticCubicPrice
public import StructuralUpstream
public import CountingPriceBridge

@[expose] public section
namespace Erdos41.FirstEllipticCountingUpstream
open Filter Set FirstEllipticCubicPrice

/-- Unconditional explicit upper bound for the exact real normalized
counting expression used by Erdős 41. -/
theorem upper (A : Set ℕ) (B : NtupleCondition A 3) (infinite : A.Infinite) :
    atTop.liminf (fun N : ℕ => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ)) ≤
      ((1000000000000000:ℝ)/1506577056202085)^(1/3:ℝ) := by
  classical
  let f := Nat.nth (·∈A)
  have inc : StrictMono f := Nat.nth_strictMono infinite
  have ran : range f=A := Nat.range_nth_of_infinite infinite
  have listB : ListTripleBridge.Unique (fun x => ∃i,f i=x) := by
    change ListTripleBridge.Unique (fun x => x∈range f)
    rw [ran]
    exact (list_B3_iff_upstream (fun x => x∈A)).mpr B
  have high := FirstEllipticCubicPrice.cofinal f (fun _ _ eq => inc.injective eq) listB
  exact CountingPriceBridge.real_bound A p q (by decide)
    (CountingPriceBridge.counts A infinite p q (by decide) high)

end Erdos41.FirstEllipticCountingUpstream
#print axioms Erdos41.FirstEllipticCountingUpstream.upper
