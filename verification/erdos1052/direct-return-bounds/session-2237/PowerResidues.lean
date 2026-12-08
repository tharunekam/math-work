module
prelude
public import Init.Data.Nat.Lemmas
public import Init.Data.Nat.Dvd
public import Init.Data.Nat.Div.Lemmas
public import Init.Omega

@[expose] public section
namespace DirectReturnPower

/-- The value of the power with exponent `2^k`, computed by `k` modular squarings. -/
def squarePow (n x : Nat) : Nat → Nat
  | 0 => x % n
  | k+1 => let y := squarePow n x k; (y*y) % n

theorem squarePow_eq (n x k : Nat) : squarePow n x k = x^(2^k)%n := by
  induction k with
  | zero => simp [squarePow]
  | succ k ih =>
    simp only [squarePow, ih, Nat.mod_mul_mod, Nat.mul_mod_mod]
    rw [Nat.pow_succ 2 k, Nat.pow_mul, Nat.pow_succ, Nat.pow_one]

/-- Reducing a congruence further preserves it at every divisor of the modulus. -/
theorem to_divisor {n d a b : Nat} (hd : d ∣ n) (h : a%n = b%n) : a%d = b%d := by
  rw [← Nat.mod_mod_of_dvd a hd, ← Nat.mod_mod_of_dvd b hd, h]

/-- At any divisor greater than two, the negative half power cannot become one. -/
theorem transfer {n d x k : Nat} (hd : d ∣ n) (large : 2 < d)
    (full : squarePow n x (k+1) = 1)
    (negative : (squarePow n x k + 1) % n = 0) :
    x^(2^(k+1)) % d = 1 ∧ x^(2^k) % d ≠ 1 := by
  rw [squarePow_eq] at full
  rw [squarePow_eq, Nat.mod_add_mod] at negative
  constructor
  · calc
      _ = (x^(2^(k+1)) % n) % d := (Nat.mod_mod_of_dvd _ hd).symm
      _ = 1 := by rw [full, Nat.mod_eq_of_lt (by omega)]
  · intro one
    have zero : (x^(2^k)+1)%d = 0 := by
      rw [← Nat.mod_mod_of_dvd _ hd, negative, Nat.zero_mod]
    rw [← Nat.mod_add_mod _ d 1, one, Nat.mod_eq_of_lt (by omega)] at zero
    contradiction

/-- Equal powers before a full period would give an earlier return to one. -/
theorem strictly_separated {x m K i j : Nat}
    (period : x^K % m = 1)
    (primitive : ∀ t, 0 < t → t < K → x^t % m ≠ 1)
    (lt : i < j) (hi : j < K) : x^i % m ≠ x^j % m := by
  intro same
  have left : i+(K-i) = K := by omega
  have right : j+(K-i) = K+(j-i) := by omega
  have poweq : x^K%m = (x^K * x^(j-i))%m := by
    calc
      _ = (x^i*x^(K-i))%m := by rw [← Nat.pow_add, left]
      _ = (x^j*x^(K-i))%m := by
        rw [← Nat.mod_mul_mod (x^i) _ m, same, Nat.mod_mul_mod]
      _ = _ := by rw [← Nat.pow_add, ← Nat.pow_add, right]
  rw [← Nat.mod_mul_mod (x^K) _ m, period, Nat.one_mul] at poweq
  exact primitive (j-i) (by omega) (by omega) poweq.symm

end DirectReturnPower
