module

prelude
public import RmsCubicPrice
public import StructuralUpstream
public import CountingPriceBridge

@[expose] public section
namespace Erdos41.RmsCubicThreshold
open Filter Set

theorem price (f : ℕ → ℕ) (inc : StrictMono f) (B3 : NtupleCondition (Set.range f) 3) (n : ℕ) :
    ∃j,n<j ∧ 3*(j+1)^3<2*f j := by
  let P := fun x : ℕ => ∃i,f i=x
  have U : ListTripleBridge.Unique P := (list_B3_iff_upstream P).2 B3
  exact RmsCubicPrice.cofinal f (fun _ _ h => inc.injective h) U n

theorem counts (A : Set ℕ) (B3 : NtupleCondition A 3) (infinite : A.Infinite) (n : ℕ) :
    ∃N,n≤N ∧ 3*(A∩Set.Icc 1 N).ncard^3<2*N := by
  apply CountingPriceBridge.counts A infinite 3 2 (by decide)
  let f := Nat.nth (·∈A)
  have inc : StrictMono f := Nat.nth_strictMono infinite
  have range : Set.range f=A := Nat.range_nth_of_infinite infinite
  have condition : NtupleCondition (Set.range f) 3 := range.symm ▸ B3
  exact price f inc condition

/-- The 3/2 rational certificate applied directly to the counting
liminf in the original Erdős problem. -/
theorem bound (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))≤
      (2/3:ℝ)^(1/3:ℝ) :=
  CountingPriceBridge.real_bound A 3 2 (by decide) (counts A h_triple h_infinite)

end Erdos41.RmsCubicThreshold
#print axioms Erdos41.RmsCubicThreshold.price
#print axioms Erdos41.RmsCubicThreshold.counts
#print axioms Erdos41.RmsCubicThreshold.bound
