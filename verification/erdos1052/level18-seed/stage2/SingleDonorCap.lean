import Init

/-! An upper bound for the exponent contributed by any individual seed divisor. -/
namespace SingleDonorCap

/-- If q and the complementary factor 2R multiply to 53^m+1 and q is −1 modulo
53^s, then 2R is also −1 modulo 53^s, provided s ≤ m. -/
theorem complementary_divisibility {m q R s : Nat} (le : s ≤ m)
    (factorization : 53^m + 1 = 2*q*R) (donor : 53^s ∣ q+1) :
    53^s ∣ 2*R+1 := by
  have powDvd : 53^s ∣ 53^m := by
    refine ⟨53^(m-s), ?_⟩
    rw [← Nat.pow_add, Nat.add_sub_of_le le]
  have product := Nat.dvd_mul_right_of_dvd donor (2*R)
  have expanded : (q+1)*(2*R) = 53^m + (2*R+1) := by
    rw [Nat.add_one_mul, show q*(2*R) = 2*q*R by ac_rfl, ← factorization]
    omega
  rw [expanded] at product
  exact (Nat.dvd_add_right powDvd).mp product

/-- A seed with q+1 = 2c·53^s, c ≥ 1029, can contribute at most (m−2)/2. -/
theorem single_donor_cap {m q R c s : Nat} (factorization : 53^m + 1 = 2*q*R)
    (successor : q+1 = 2*c*53^s) (residual : 1029 ≤ c) : 2*s+2 ≤ m := by
  let X := 53^s
  have xpos : 0 < X := Nat.pow_pos (by decide)
  have rpos : 1 ≤ R := by
    cases R with
    | zero => simp at factorization
    | succ => omega
  have lower := Nat.mul_le_mul_right X (show 2058 ≤ 2*c by omega)
  change q+1 = 2*c*X at successor
  have qlarge : 2057*X ≤ q := by omega
  have inclusion : q ≤ 2*q*R := by
    have h := Nat.mul_le_mul_left (2*q) rpos
    omega
  have hs : s ≤ m := by
    by_cases yes : s ≤ m
    · exact yes
    · have small : 53^m ≤ X := Nat.pow_le_pow_right (by decide) (by omega)
      omega
  have dx : 53^s ∣ q+1 := ⟨2*c, by rw [successor, Nat.mul_comm]⟩
  have complementary := complementary_divisibility hs factorization dx
  have xbound : X ≤ 2*R+1 := Nat.le_of_dvd (by omega) complementary
  have square_pos : 0 < X*X := Nat.mul_pos xpos xpos
  have scaled := Nat.mul_le_mul_left (55*X) (show X ≤ 4*R by omega)
  have qscale := Nat.mul_le_mul_right (2*R) (show 110*X ≤ q by omega)
  have bound : 55*(X*X) ≤ 53^m+1 := calc
    _ = (55*X)*X := (Nat.mul_assoc ..).symm
    _ ≤ (55*X)*(4*R) := scaled
    _ = (110*X)*(2*R) := by
      change (55*X)*((2*2)*R) = ((55*2)*X)*(2*R)
      ac_rfl
    _ ≤ q*(2*R) := qscale
    _ = 2*q*R := by ac_rfl
    _ = _ := factorization.symm
  by_cases done_ : 2*s+2 ≤ m
  · exact done_
  · have small := Nat.pow_le_pow_right (show 0 < 53 by decide) (show m ≤ s+s+1 by omega)
    have value : 53^(s+s+1) = (X*X)*53 := by rw [Nat.pow_succ, Nat.pow_add]
    rw [value] at small
    omega


/-- Both complementary factors have successor divisible by X = 53^s. Their
successor quotients A and B satisfy X ∣ A+B, forcing the cubic bound. -/
theorem cubic_donor_cap {m q R c s : Nat} (factorization : 53^m + 1 = 2*q*R)
    (successor : q+1 = 2*c*53^s) (residual : 1029 ≤ c) : 3*s ≤ m := by
  let X := 53^s
  let A := 2*c
  let Y := 2*R
  have xpos : 0 < X := Nat.pow_pos (by decide)
  have ppos : 0 < 53^m := Nat.pow_pos (by decide)
  have qy : q*Y = 53^m+1 := by
    rw [factorization]
    dsimp [Y]
    ac_rfl
  have qpos : 1 ≤ q := by
    by_cases z : q = 0
    · rw [z, Nat.zero_mul] at qy
      omega
    · omega
  have ypos : 1 ≤ Y := by
    by_cases z : Y = 0
    · rw [z, Nat.mul_zero] at qy
      omega
    · omega
  have ax : q+1 = A*X := successor
  have dx : 53^s ∣ q+1 := ⟨A, by rw [ax, Nat.mul_comm]⟩
  have cap := single_donor_cap factorization successor residual
  obtain ⟨B, hb⟩ := complementary_divisibility (by omega : s ≤ m) factorization dx
  have bx : Y+1 = B*X := by
    rw [Nat.mul_comm B X]
    exact hb
  have apos : 1 ≤ A := by dsimp [A]; omega
  have bpos : 1 ≤ B := by
    by_cases z : B = 0
    · rw [z, Nat.zero_mul] at bx
      omega
    · omega
  let Z := 53^(m-(s+s))
  have pow : 53^m = X*X*Z := by
    dsimp [X,Z]
    rw [← Nat.pow_add, ← Nat.pow_add, Nat.add_sub_of_le (show s+s ≤ m by omega)]
  have expand : (q+1)*(Y+1) = 53^m + (q+1 + (Y+1)) := by
    rw [Nat.add_one_mul, Nat.mul_add_one, qy]
    omega
  rw [ax, bx, pow, ← Nat.add_mul] at expand
  have canc : (A*B*X)*X = (X*Z+(A+B))*X := by
    rw [Nat.add_mul]
    calc
      _ = (A*X)*(B*X) := by ac_rfl
      _ = _ := expand
      _ = _ := by ac_rfl
  have sum_eq := Nat.eq_of_mul_eq_mul_right xpos canc
  have d : X ∣ X*Z+(A+B) := sum_eq ▸ Nat.dvd_mul_left X (A*B)
  have dsum := (Nat.dvd_add_right (Nat.dvd_mul_right X Z)).mp d
  have sum_bound : X ≤ A+B := Nat.le_of_dvd (by omega) dsum
  have a_bound := Nat.mul_le_mul_left A bpos
  have b_bound := Nat.mul_le_mul_right B apos
  have ab : X ≤ 2*(A*B) := by omega
  have cube := Nat.mul_le_mul_right (X*X) ab
  have pair := Nat.mul_le_mul (show q+1 ≤ 2*q by omega) (show Y+1 ≤ 2*Y by omega)
  have upper : X*(X*X) ≤ 8*(53^m+1) := calc
    _ ≤ (2*(A*B))*(X*X) := cube
    _ = 2*((A*X)*(B*X)) := by ac_rfl
    _ = 2*((q+1)*(Y+1)) := by rw [← ax, ← bx]
    _ ≤ 2*((2*q)*(2*Y)) := Nat.mul_le_mul_left 2 pair
    _ = 8*(q*Y) := by change _ = (2*(2*2))*(q*Y); ac_rfl
    _ = _ := by rw [qy]
  by_cases done_ : 3*s ≤ m
  · exact done_
  · have small := Nat.pow_le_pow_right (show 0 < 53 by decide) (show m+1 ≤ s+(s+s) by omega)
    rw [Nat.pow_succ, Nat.pow_add, Nat.pow_add] at small
    change 53^m*53 ≤ X*(X*X) at small
    omega

end SingleDonorCap
