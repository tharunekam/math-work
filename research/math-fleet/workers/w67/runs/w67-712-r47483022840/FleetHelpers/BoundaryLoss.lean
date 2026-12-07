prelude
import FleetHelpers.SquareClip

namespace FleetHelpers.SquarePolar

/-- Removing outgoing mass d increases the squared residual by at most twice a*d
whenever the original residual before clipping is at most a. -/
theorem boundary_loss (x a d : Int) (ha : 0≤a) (hd : 0≤d) (cap : x≤a) :
    sq (pos x)-sq (pos (x-d)) ≤ 2*(a*d) := by
  have ad := Int.mul_nonneg ha hd
  by_cases hx : 0≤x
  · by_cases hxd : 0≤x-d
    · simp only [pos,if_pos hx,if_pos hxd,sq]
      have p := Int.mul_nonneg hd (show 0≤a-x by omega)
      have q := Int.mul_nonneg hd hd
      simp only [Int.mul_sub] at p
      rw [Int.mul_comm d a,Int.mul_comm d x] at p
      simp only [Int.mul_sub,Int.sub_mul]
      rw [Int.mul_comm d x]
      omega
    · simp only [pos,if_pos hx,if_neg hxd,sq,Int.mul_zero,Int.sub_zero]
      have p := Int.mul_nonneg hx (show 0≤a-x by omega)
      have q := Int.mul_nonneg ha (show 0≤d-x by omega)
      simp only [Int.mul_sub] at p q
      rw [Int.mul_comm x a] at p
      omega
  · have hxd : ¬0≤x-d := by omega
    simp only [pos,if_neg hx,if_neg hxd,sq,Int.mul_zero,Int.sub_self]
    omega

theorem weighted_boundary_loss (x a d w : Int) (ha : 0≤a) (hd : 0≤d)
    (hw : 0≤w) (cap : x≤a) :
    w*(sq (pos x)-sq (pos (x-d))) ≤ 2*(w*(a*d)) := by
  have h := boundary_loss x a d ha hd cap
  have p := Int.mul_nonneg hw
    (show 0≤2*(a*d)-(sq (pos x)-sq (pos (x-d))) by omega)
  rw [Int.mul_sub,← Int.mul_assoc w 2 (a*d),Int.mul_comm w 2,Int.mul_assoc] at p
  omega

#print axioms boundary_loss
#print axioms weighted_boundary_loss
end FleetHelpers.SquarePolar
