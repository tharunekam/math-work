import Init

namespace PrimePathOddQuotient

/-- The quotient of `X^(2*n+1)+1` by `X+1`, written as a sum of
    nonnegative terms when `X ≥ 1`. -/
def quotient (X : Nat) : Nat → Nat
  | 0 => 1
  | n + 1 => quotient X n + X^(2*n+1) * (X-1)

theorem quotient_spec (X n : Nat) (hX : 0 < X) :
    (X+1) * quotient X n = X^(2*n+1) + 1 := by
  cases X with
  | zero => omega
  | succ x =>
    induction n with
    | zero => simp [quotient]
    | succ n ih =>
      have he : 2*(n+1)+1 = (2*n+1)+2 := by omega
      have hs : (x+1)^2 = (x+1)*(x+1) := by simp [Nat.pow_succ]
      rw [quotient, Nat.mul_add, ih, he, Nat.pow_add (x+1) (2*n+1) 2, hs]
      generalize (x+1)^(2*n+1) = z
      change z+1 + (x+1+1)*(z*x) = z*((x+1)*(x+1))+1
      simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
      ac_rfl

theorem quotient_pos (X n : Nat) : 0 < quotient X n := by
  induction n with
  | zero => simp [quotient]
  | succ n ih =>
    rw [quotient]
    omega

theorem quotient_gt_one (X n : Nat) (hX : 1 < X) (hn : 0 < n) :
    1 < quotient X n := by
  cases n with
  | zero => omega
  | succ n =>
    have h₁ := quotient_pos X n
    have h₂ : 0 < X^(2*n+1) * (X-1) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
    rw [quotient]
    omega

theorem exists_odd_factor (L q : Nat) (hL : 0 < L) (hq : 3 ≤ q)
    (hodd : q % 2 = 1) :
    ∃ A, (2^L + 1)*A = (2^L)^q + 1 ∧ 1 < A ∧ A % 2 = 1 := by
  let n := q/2
  have he : q = 2*n+1 := by dsimp [n]; omega
  have hn : 0 < n := by dsimp [n]; omega
  have hX : 1 < 2^L := Nat.one_lt_two_pow_iff.mpr (by omega)
  have hprod : (2^L+1) * quotient (2^L) n = (2^L)^q+1 := by
    rw [he, quotient_spec _ _ (by omega)]
  refine ⟨quotient (2^L) n, hprod, quotient_gt_one _ _ hX hn, ?_⟩
  have hbase : (2^L)%2 = 0 := by
    cases L with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  have hp : ((2^L)^q)%2 = 0 := by
    cases q with
    | zero => omega
    | succ k => rw [Nat.pow_succ, Nat.mul_mod, hbase]; simp
  have hm := congrArg (fun t : Nat => t%2) hprod
  change ((2^L+1)*quotient (2^L) n)%2 = ((2^L)^q+1)%2 at hm
  have hleft : (2^L+1)%2 = 1 := by rw [Nat.add_mod, hbase]
  have hright : ((2^L)^q+1)%2 = 1 := by rw [Nat.add_mod, hp]
  rw [Nat.mul_mod, hleft, hright] at hm
  simpa using hm

theorem gcd_two_power (A e : Nat) (hodd : A % 2 = 1) :
    Nat.gcd A (2^e) = 1 := by
  apply Nat.gcd_pow_right_of_gcd_eq_one
  rw [Nat.gcd_comm A 2, Nat.gcd_rec 2 A, hodd, Nat.gcd_one_left]

theorem cancel_two_power (A v e : Nat) (hodd : A % 2 = 1)
    (h : A ∣ v * 2^e) : A ∣ v := by
  have hd : A ∣ v * Nat.gcd A (2^e) := Nat.dvd_mul_gcd_iff_dvd_mul.mpr h
  simpa [gcd_two_power A e hodd] using hd

theorem cancel_level_power (A v L e : Nat) (hodd : A % 2 = 1)
    (h : A ∣ v * (2^L)^e) : A ∣ v := by
  rw [← Nat.pow_mul] at h
  exact cancel_two_power A v (L*e) hodd h

end PrimePathOddQuotient
