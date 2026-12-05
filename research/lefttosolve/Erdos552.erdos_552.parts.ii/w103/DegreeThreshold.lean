import Std

namespace Erdos552.DegreeThreshold

/-- A codegree-one graph of minimum degree at least d has
deg(v)(d-1) ≤ N-1. Near the square-root bound this forces every degree
into a constant-width interval. -/
theorem degreeUpper {n c d a : Nat} (near : n ≤ (d+c)^2)
    (paths : a*(d-1) < n) (large : (c+2)^2 ≤ d) : a ≤ d+2*c+2 := by
  have dpos : 0 < d := by
    have h := Nat.zero_le (c*c)
    grind
  have succ : (d-1).succ = d := by omega
  by_cases ok : a ≤ d+2*c+2
  · exact ok
  · have h := Nat.mul_le_mul_right (d-1) (show d+2*c+3 ≤ a by omega)
    have expand : (d+2*c+3)*(d-1)+(d+2*c+3) = (d+2*c+3)*d := by
      rw [← Nat.mul_succ, succ]
    grind

/-- A dense-side cut only needs a pointwise square-root bound on its size.
Choose p=d-D. This integral estimate gives such a p uniformly in all
cuts with s ≤ A t and s+t ≤ N, without rational or real square roots. -/
theorem cutSquare {a s t d c D n : Nat} (size : s+t ≤ n) (cut : s ≤ a*t)
    (near : n ≤ (d+c)^2) (large : D + (3*a+1)*(c+D) ≤ d) :
    ∃ p : Nat, s ≤ p*p ∧ p+D ≤ d := by
  let p := d-D
  let L := c+D
  have split : d = p+D := by dsimp [p]; omega
  have root : d+c = p+L := by dsimp [L]; omega
  have amt : (3*a+1)*L ≤ p := by dsimp [L]; omega
  have Lp : L ≤ p := by
    have h := Nat.mul_le_mul_right L (show 1 ≤ 3*a+1 by omega)
    omega
  have hsum := Nat.mul_le_mul_left a size
  have hcap := Nat.mul_le_mul_left a near
  have left := Nat.mul_le_mul_left (a*L) Lp
  have right := Nat.mul_le_mul_right p amt
  have hquad : a*((p+L)^2) ≤ (a+1)*(p*p) := by grind
  have hprod : (a+1)*s ≤ (a+1)*(p*p) := by
    rw [root] at hcap
    grind
  exact ⟨p, Nat.le_of_mul_le_mul_left hprod (by omega), by omega⟩

#print axioms degreeUpper
#print axioms cutSquare
end Erdos552.DegreeThreshold
