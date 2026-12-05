module
prelude
public import CubicMovingGapRate

@[expose] public section
namespace Erdos41.CubicMovingGapCount
open CrossingHorizon CubicGapCharge CubicGapPartition MovingRankTransfer CubicMovingGapRate WideDyadicHarmonic

theorem cap_weight (f : Nat → Nat) {d : Nat} (cap : ∀i,f i≤(d*(i+1))^3) (T j : Nat) :
    weight f T j≤3888*d^3*T := by
  let R := rank j
  let w := weight f T j
  have bound : w*R^3≤486*T*gap f j := Nat.div_mul_le_self _ _
  have high := Nat.mul_le_mul_left d (show j+1+1≤2*R by dsimp only [R,rank]; omega)
  have geom := Nat.le_trans (cap (j+1)) (Nat.pow_le_pow_left high 3)
  have gaple : gap f j≤f (j+1) := Nat.sub_le _ _
  have cost := Nat.mul_le_mul_left (486*T) (Nat.le_trans gaple geom)
  have eq : 486*T*(d*(2*R))^3=(3888*d^3*T)*R^3 := by grind only
  rw [eq] at cost
  exact Nat.le_of_mul_le_mul_right (Nat.le_trans bound cost) (Nat.pow_pos (Nat.succ_pos j))

/-- Under a common cubic cap, the moving interval contains linearly
many distinct ranks with a gap above the growing cube-root threshold. -/
theorem count (f : Nat → Nat) (inc : Increasing f) (valid : ListTripleBridge.Unique (fun x => ∃i,f i=x))
    (d : Nat) (cap : ∀i,f i≤(d*(i+1))^3) (q m N : Nat) (late : 131072^3≤q) (mp : 0<m)
    (edge : m*2^q≤N) :
    q≤6612480*3888*d^3*(selected m N (cutoff q) f).length := by
  obtain ⟨T,tp,step⟩ := first f inc valid q m N late mp edge
  let xs := selected m N (cutoff q) f
  have budget := measure_cap xs (weight f T) (3888*d^3*T) (fun j _ => cap_weight f cap T j)
  have sum := Nat.le_trans step (Nat.mul_le_mul_left 6612480 budget)
  have eq : 6612480*(xs.length*(3888*d^3*T))=(6612480*3888*d^3*xs.length)*T := by ac_rfl
  rw [eq] at sum
  exact Nat.le_of_mul_le_mul_right sum tp

end Erdos41.CubicMovingGapCount
#print axioms Erdos41.CubicMovingGapCount.cap_weight
#print axioms Erdos41.CubicMovingGapCount.count
