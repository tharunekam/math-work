import ThreeAdic

/-! # Exact powers of 3 in the free coordinates of Sun's ternary residual -/

namespace A308734Research

private theorem square_mod_three {x : Nat} :
    x^2 % 3 = (if 3 ∣ x then 0 else 1) := by
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  rw [Nat.mul_mod x x]
  have hx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases hx with hx | hx | hx <;> split <;> simp_all <;> omega

private theorem unit_coordinates {v s t : Nat} (hv : ¬ 3 ∣ v)
    (hsum : 3 ∣ v^2 + s^2 + t^2) : (¬ 3 ∣ s) ∧ (¬ 3 ∣ t) := by
  have h := Nat.mod_eq_zero_of_dvd hsum
  rw [Nat.add_mod, Nat.add_mod (v^2), square_mod_three, square_mod_three,
    square_mod_three, if_neg hv] at h
  by_cases hs : 3 ∣ s <;> by_cases ht : 3 ∣ t <;> simp_all

private theorem three_not_dvd_two_pow (a : Nat) : ¬ 3 ∣ 2^a := by
  induction a with
  | zero => decide
  | succ a ih => rw [Nat.pow_succ]; omega

/-- When 3 times 9^b divides the ternary residual and its restricted
coefficient is a unit at 3, its two free coordinates have valuation b. -/
theorem three_adic_free_coordinates {v b x y : Nat} (hv : ¬ 3 ∣ v)
    (h : 3 * 9^b ∣ v^2 * 9^b + x^2 + y^2) :
    (3^b ∣ x ∧ ¬ 3^(b+1) ∣ x) ∧ (3^b ∣ y ∧ ¬ 3^(b+1) ∣ y) := by
  have h9 := Nat.dvd_trans (Nat.dvd_mul_left (9^b) 3) h
  obtain ⟨⟨s, rfl⟩, ⟨t, rfl⟩⟩ := three_adic_ternary_descent (Nat.le_refl b) h9
  have hsquares : (3^b)^2 = 9^b := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  have reduced : 9^b * 3 ∣ 9^b * (v^2 + s^2 + t^2) := by
    rw [Nat.mul_comm (9^b) 3,
      show 9^b * (v^2 + s^2 + t^2) = v^2 * 9^b + (3^b*s)^2 + (3^b*t)^2 by
        rw [← hsquares]; grind]
    exact h
  have units := unit_coordinates hv
    (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 9)) reduced)
  have exact_coord (z : Nat) (hz : ¬ 3 ∣ z) :
      3^b ∣ 3^b*z ∧ ¬ 3^(b+1) ∣ 3^b*z := by
    refine ⟨⟨z, rfl⟩, ?_⟩
    rw [Nat.pow_succ]
    exact fun hh => hz (Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide : 0 < 3)) hh)
  exact ⟨exact_coord s units.1, exact_coord t units.2⟩

/-- In every ternary witness with odd valuation at 3, both free
coordinates contain exactly as many factors of 3 as the restricted one. -/
theorem sun_three_adic_exact_valuations {k u a b x y : Nat} (hu : ¬ 3 ∣ u)
    (h : 3^(2*k+1) * u = (2^a * 3^b)^2 + x^2 + y^2) :
    b ≤ k ∧ (3^b ∣ x ∧ ¬ 3^(b+1) ∣ x) ∧ (3^b ∣ y ∧ ¬ 3^(b+1) ∣ y) := by
  have hb := sun_three_adic_exponent_bound hu h
  refine ⟨hb, three_adic_free_coordinates (v := 2^a) (three_not_dvd_two_pow a) ?_⟩
  have hsquares : 9^b = (3^b)^2 := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  rw [hsquares, ← Nat.mul_pow, ← h]
  have hdiv : 3^(2*b+1) ∣ 3^(2*k+1) := Nat.pow_dvd_pow 3 (by omega)
  have hfac : 3 * (3^b)^2 = 3^(2*b+1) := by
    rw [Nat.pow_succ 3 (2*b), Nat.mul_comm 3, ← Nat.pow_mul, Nat.mul_comm b]
  exact hfac ▸ Nat.dvd_trans hdiv (Nat.dvd_mul_right _ _)

end A308734Research
