import ExtendedSeed53

namespace ExtendedSeed53

private theorem divides_odd_power {q a : Nat} (base : q ∣ a+1) (v : Nat) : q ∣ a^(2*v+1)+1 := by
  induction v with
  | zero => simpa using base
  | succ v ih =>
    rw [show 2*(v+1)+1 = (2*v+1)+2 by omega, Nat.pow_add]
    cases a with
    | zero => simpa using base
    | succ a =>
      have identity (x : Nat) :
          x*(a+1)^2+1 = (x+1) + (x*a)*((a+1)+1) := by
        simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_add, Nat.add_mul,
          Nat.mul_one, Nat.mul_assoc]
        omega
      rw [identity]
      exact Nat.dvd_add ih (Nat.dvd_mul_left_of_dvd base _)

/-- Each of the 263 listed seeds divides the full 53-component whenever its cofactor divides the odd part. -/
theorem seed_dvd_odd_multiple {d q v : Nat} (mem : (d,q) ∈ seeds) :
    q ∣ 53^((262144*d)*(2*v+1))+1 := by
  rw [Nat.pow_mul]
  exact divides_odd_power (seed_dvd mem) v

end ExtendedSeed53
