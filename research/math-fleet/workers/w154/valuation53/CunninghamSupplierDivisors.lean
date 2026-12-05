import Init

/-! Congruences excluding the alternative small parents of the two Mersenne
terminals. No catalogue or primality assumption enters these identities. -/
namespace CunninghamSupplierDivisors

private theorem power_one_plus {a d z : Nat} (h : a=1+d*z) (n : Nat) :
    ∃ t, a^n=1+d*t := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨z+t*a, ?_⟩
    calc
      a^(n+1) = (1+d*t)*a := by rw [Nat.pow_succ,ht]
      _ = a+d*(t*a) := by rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
      _ = 1+d*(z+t*a) := by rw [Nat.mul_add,← Nat.add_assoc,← h]

private theorem lower_power_dvd (a n : Nat) (ha : 0<a) : a-1 ∣ a^n-1 := by
  obtain ⟨t,ht⟩ := power_one_plus (d:=a-1) (z:=1) (a:=a) (by rw [Nat.mul_one]; omega) n
  exact ⟨t,by omega⟩

private theorem upper_square_dvd (a n : Nat) (ha : 0<a) : a+1 ∣ (a^2)^n-1 := by
  have base : a^2 = 1+(a+1)*(a-1) := by
    cases a with
    | zero => omega
    | succ b =>
      rw [Nat.pow_two]
      change (b+1)*(b+1) = 1+(b+1+1)*b
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
      omega
  obtain ⟨t,ht⟩ := power_one_plus base n
  exact ⟨t,by omega⟩

private theorem remap (s k n : Nat) (hn : s+1=k*n) : 4^(s+1)=(2^k)^(2*n) := by
  calc
    _ = (2^2)^(k*n) := by rw [hn]
    _ = 2^(2*(k*n)) := (Nat.pow_mul 2 2 (k*n)).symm
    _ = 2^(k*(2*n)) := congrArg (fun x : Nat => 2^x) (Nat.mul_left_comm 2 k n)
    _ = _ := Nat.pow_mul 2 k (2*n)

/-- The obstruction modulus for a nondoubling predecessor of the long chain. -/
theorem minus_divisor {s k : Nat} (hk : k ∣ s+1) : 2^k-1 ∣ 4^(s+1)-1 := by
  obtain ⟨n,hn⟩ := hk
  rw [remap s k n hn]
  exact lower_power_dvd _ _ (Nat.two_pow_pos k)

/-- The obstruction modulus for a predecessor of 4X−3. -/
theorem plus_divisor {s k : Nat} (hk : k+1 ∣ s+1) : 2^(k+1)+1 ∣ 4^(s+1)-1 := by
  obtain ⟨n,hn⟩ := hk
  rw [remap s (k+1) n hn,Nat.pow_mul]
  exact upper_square_dvd _ _ (Nat.two_pow_pos _)

/-- A candidate y·p−1 on the long chain has the proper-divisor candidate y−1
whenever y−1 divides p−1. -/
theorem alternative_link {y p : Nat} (hy : 0<y) (hp : 0<p) (div : y-1 ∣ p-1) :
    y-1 ∣ y*p-1 := by
  have z := Nat.dvd_add (Nat.dvd_mul_right (y-1) p) div
  have le := Nat.le_mul_of_pos_left p hy
  have sub : (y-1)*p = y*p-p := by rw [Nat.sub_mul,Nat.one_mul]
  have eqn : (y-1)*p+(p-1)=y*p-1 := by omega
  exact eqn ▸ z

/-- For h equal to 4^(s+1)−3 the other exceptional path has an obstruction
with modulus 2y+1. -/
theorem alternative_least {y h : Nat} (div : 2*y+1 ∣ h+2) : 2*y+1 ∣ y*h-1 := by
  have hd := Nat.dvd_mul_left_of_dvd div y
  have hz := Nat.dvd_sub hd (Nat.dvd_refl (2*y+1))
  have eqn : y*(h+2)-(2*y+1)=y*h-1 := by
    rw [Nat.mul_add,Nat.mul_two,Nat.two_mul]
    omega
  exact eqn ▸ hz

end CunninghamSupplierDivisors
