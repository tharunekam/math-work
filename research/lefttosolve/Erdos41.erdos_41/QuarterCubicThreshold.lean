module

prelude
public import QuarterCubicPrice
public import StructuralUpstream
public import CountingPriceBridge

@[expose] public section
namespace Erdos41.QuarterCubicThreshold
open Filter Set

theorem price (f : ℕ → ℕ) (inc : StrictMono f) (B3 : NtupleCondition (Set.range f) 3) (n : ℕ) :
    ∃j,n<j ∧ 5*(j+1)^3<4*f j := by
  let P := fun x : ℕ => ∃i,f i=x
  have U : ListTripleBridge.Unique P := (list_B3_iff_upstream P).2 B3
  exact QuarterCubicPrice.grid.cofinal 5 4 (by decide) (by decide) QuarterCubicPrice.base_pos
    QuarterCubicPrice.separates f (fun _ _ h => inc.injective h) U n

theorem counts (A : Set ℕ) (B3 : NtupleCondition A 3) (infinite : A.Infinite) (n : ℕ) :
    ∃N,n≤N ∧ 5*(A∩Set.Icc 1 N).ncard^3<4*N := by
  apply CountingPriceBridge.counts A infinite 5 4 (by decide)
  let f := Nat.nth (·∈A)
  have inc : StrictMono f := Nat.nth_strictMono infinite
  have range : Set.range f=A := Nat.range_nth_of_infinite infinite
  have condition : NtupleCondition (Set.range f) 3 := range.symm ▸ B3
  exact price f inc condition

/-- The 5/4 rational certificate applied directly to the counting
liminf in the original Erdős problem. -/
theorem bound (A : Set ℕ) (h_triple : NtupleCondition A 3) (h_infinite : A.Infinite) :
    Filter.atTop.liminf (fun N => (A∩Icc 1 N).ncard/(N:ℝ)^(1/3:ℝ))≤
      (4/5:ℝ)^(1/3:ℝ) :=
  CountingPriceBridge.real_bound A 5 4 (by decide) (counts A h_triple h_infinite)

end Erdos41.QuarterCubicThreshold
#print axioms Erdos41.QuarterCubicThreshold.price
#print axioms Erdos41.QuarterCubicThreshold.counts
#print axioms Erdos41.QuarterCubicThreshold.bound
