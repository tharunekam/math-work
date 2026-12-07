prelude
import AllOldDivisors
import BitNumerical769552
namespace W388Extension
open W388CoverCertificate
private theorem align : anchor+366 = W388BitNumerical769552.anchor+factor*multiplier := by decide +kernel
theorem old_interval : ∀ i, 367≤i → i<769918 → HasSmallDivisor anchor 128257 i := by
  intro i lo hi
  let j := i-366
  have low : 1≤j := by dsimp [j]; omega
  have high : j≤769551 := by dsimp [j]; omega
  obtain ⟨d,dt,dx,dv⟩ := W388BitNumerical769552.small_divisors j low high
  have step := Nat.dvd_add dv (Nat.dvd_mul_right_of_dvd (all_old_divisors d dt dx) multiplier)
  refine ⟨d,dt,by omega,?_⟩
  have ix : i=366+j := by dsimp [j]; omega
  have eq : anchor+i = (W388BitNumerical769552.anchor+j) + factor*multiplier := by
    calc
      anchor+i = (anchor+366)+j := by rw [ix, Nat.add_assoc]
      _ = (W388BitNumerical769552.anchor+factor*multiplier)+j := by rw [align]
      _ = _ := Nat.add_right_comm _ _ _
  rw [eq]
  exact step
#print axioms old_interval
end W388Extension
