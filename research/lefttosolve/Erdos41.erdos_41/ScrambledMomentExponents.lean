import Init

namespace Erdos41.ScrambledMomentExponents

/-- The multiplicative-character exponent of a monomial on
the chart t ↦ (t,t^(2*r),t^(3*r^2)) over the field with r^3 elements. -/
def weight (r i j k : Nat) : Nat :=
  (i + 2*r*j + 3*r*r*k) % (r*r*r - 1)

/-- Lists each monomial of total degree strictly less than r once. -/
def weights (r : Nat) : List Nat :=
  (List.range r).flatMap fun i =>
    (List.range (r-i)).flatMap fun j =>
      (List.range (r-i-j)).map fun k => weight r i j k

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem five : (weights 5).Nodup := by decide +kernel
theorem seven : (weights 7).Nodup := by decide +kernel

theorem counts : (weights 5).length = 35 ∧ (weights 7).length = 84 := by
  decide +kernel

/-- The degree-r relation is X_3^r - X_1^3. -/
theorem first_collisions :
    weight 5 0 0 5 = weight 5 3 0 0 ∧
    weight 7 0 0 7 = weight 7 3 0 0 := by decide +kernel

#print axioms Erdos41.ScrambledMomentExponents.five
#print axioms Erdos41.ScrambledMomentExponents.seven
#print axioms Erdos41.ScrambledMomentExponents.counts
#print axioms Erdos41.ScrambledMomentExponents.first_collisions

end Erdos41.ScrambledMomentExponents
