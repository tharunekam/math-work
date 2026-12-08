import Power53DyadicPeriod
import SmallSectorDivisor

/-! No small odd-multiplier sector at a sufficiently high dyadic level
has a prime seed whose odd successor is a power of 53. -/
namespace SectorSuccessor53

/-- The progression required of an odd prime divisor of a dyadic power
plus one suffices to exclude every pure 53-power odd successor. -/
theorem not_pure {k d p s : Nat} (stride : 2^(k+3) ∣ p-1)
    (size : 2^(4*d) < 53^(2^k)) (nontrivial : 1 < p)
    (seed : p ∣ 53^(2^(k+2)*d)+1) : p+1 ≠ 2*53^s := by
  intro shape
  have positive : 0 < 53^s := Nat.pow_pos (by decide)
  have pred : 2^(k+2) ∣ 53^s-1 := by
    obtain ⟨w,hw⟩ := stride
    refine ⟨w, ?_⟩
    rw [show k+3=(k+2)+1 by omega, Nat.pow_succ,
      Nat.mul_comm (2^(k+2)) 2, Nat.mul_assoc] at hw
    omega
  obtain ⟨j,hj⟩ := (Power53Order.dvd_sub_one_iff s k).mp pred
  have jpos : 1 ≤ j := by
    cases j with
    | zero => simp [hj] at shape; omega
    | succ => omega
  let C := 53^(2^k)
  have pc : 2*C^j-1 = p := by
    have poweq : 53^s = C^j := by rw [hj,Nat.pow_mul]
    omega
  have cge : 3 ≤ C := by
    have lower := Nat.pow_le_pow_right (n := 53) (i := 1) (by decide) (Nat.two_pow_pos k)
    exact Nat.le_trans (by decide : 3 ≤ 53^1) lower
  have eq : C^(4*d) = 53^(2^(k+2)*d) := by
    dsimp only [C]
    rw [← Nat.pow_mul, Nat.pow_add, Nat.mul_assoc]
  exact SmallSectorDivisor.small_sector cge jpos size (pc ▸ (eq ▸ seed))

end SectorSuccessor53
