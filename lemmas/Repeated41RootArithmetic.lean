module
prelude
public import Init
import Init.Omega

public section
namespace Repeated41RootArithmetic

/-- 2 has period 20 modulo both 25 and 41. A zero of 2^a+1 modulo 41
forces the simultaneous zero modulo 25. -/
theorem twentyFive_of_fortyOne (a : Nat) : 41 ∣ 2^a+1 → 25 ∣ 2^a+1 := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases small : a < 20
    · have table : ∀ i : Fin 20, (41 ∣ 2^(i:Nat)+1 → 25 ∣ 2^(i:Nat)+1) := by decide +kernel
      exact table ⟨a,small⟩
    · let t := a-20
      have ht : t < a := by dsimp [t]; omega
      have ha : a = t+20 := by dsimp [t]; omega
      have form : 2^a+1 = 2^t+1+1048575*2^t := by
        calc 2^a+1 = 2^t*2^20+1 := by rw [ha,Nat.pow_add]
             _ = _ := by rw [show (2:Nat)^20=1048576 by decide,Nat.mul_comm (2^t)]; omega
      intro h41
      have old : 41 ∣ 2^t+1 := by
        rw [form] at h41
        exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd (by decide : 41 ∣ 1048575) _)).mpr h41
      have h25 := ih t ht old
      rw [form]
      exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right_of_dvd (by decide : 25 ∣ 1048575) _)).mp h25

end Repeated41RootArithmetic
#print axioms Repeated41RootArithmetic.twentyFive_of_fortyOne
