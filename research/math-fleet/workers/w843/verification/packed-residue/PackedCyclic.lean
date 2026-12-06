prelude
import PackedRows

namespace Fleet687.PackedRows

private theorem power_cycle (b p n : Nat) (hb : 0 < b) :
    b^n % (b^p - 1) = b^(n % p) % (b^p - 1) := by
  let m := b^p - 1
  change b^n % m = b^(n % p) % m
  have base : b^p % m = 1 % m := by
    have positive : 0 < b^p := Nat.pow_pos hb
    calc
      _ = (m+1) % m := congrArg (· % m) (by dsimp [m]; omega)
      _ = _ := Nat.add_mod_left _ _
  have cycles : (b ^ p) ^ (n/p) % m = 1 % m := by
    calc
      _ = ((b^p) % m)^(n/p) % m := Nat.pow_mod _ _ _
      _ = (1 % m)^(n/p) % m := by rw [base]
      _ = (1:Nat)^(n/p) % m := (Nat.pow_mod _ _ _).symm
      _ = _ := by rw [Nat.one_pow]
  have factor : b^n = b^(n % p) * (b^p)^(n/p) := by
    calc
      _ = b^(n % p + p*(n/p)) := congrArg (b ^ ·) (Nat.mod_add_div n p).symm
      _ = _ := by rw [Nat.pow_add, Nat.pow_mul]
  rw [factor]
  calc
    _ = ((b^(n%p) % m) * (((b ^ p) ^ (n/p)) % m)) % m := Nat.mul_mod _ _ _
    _ = ((b^(n%p) % m) * (1 % m)) % m := by rw [cycles]
    _ = (b^(n % p) * 1) % m := (Nat.mul_mod _ _ _).symm
    _ = _ := by rw [Nat.mul_one]

private theorem encoded_mod (b p : Nat) (ss : Samples) (hb : 0 < b) :
    encoded b 0 ss % (b ^ p - 1) = encoded b p ss % (b ^ p - 1) := by
  let m := b^p - 1
  change encoded b 0 ss % m = encoded b p ss % m
  induction ss with
  | nil => rfl
  | cons s ss ih =>
    have one : (s.2 * b^s.1) % m = (s.2 * b^(s.1 % p)) % m := by
      calc
        _ = (s.2 % m * (b^s.1 % m)) % m := Nat.mul_mod _ _ _
        _ = (s.2 % m * (b^(s.1 % p) % m)) % m := by rw [power_cycle b p s.1 hb]
        _ = _ := (Nat.mul_mod _ _ _).symm
    change (s.2 * b^(s.1 % 0) + encoded b 0 ss) % m =
      (s.2 * b^(s.1 % p) + encoded b p ss) % m
    rw [Nat.mod_zero]
    calc
      _ = ((s.2 * b^s.1) % m + encoded b 0 ss % m) % m := Nat.add_mod _ _ _
      _ = ((s.2 * b^(s.1 % p)) % m + encoded b p ss % m) % m := by rw [one, ih]
      _ = _ := (Nat.add_mod _ _ _).symm

private theorem encoded_le (b k : Nat) (ss : Samples) (hb : 0 < b) :
    encoded b (k+1) ss ≤ weight ss * b^k := by
  induction ss with
  | nil => exact Nat.zero_le _
  | cons s ss ih =>
    change s.2 * b^(s.1 % (k+1)) + encoded b (k+1) ss ≤ (s.2 + weight ss) * b^k
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb
      (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.zero_lt_succ _))))) ih

/-- Reducing the full site encoding modulo b^p−1 packs all residues at p simultaneously. -/
theorem cyclic_eq_encoded (b p : Nat) (ss : Samples) (small : weight ss + 1 < b) (hp : 0 < p) :
    encoded b 0 ss % (b^p - 1) = encoded b p ss := by
  have hb : 0 < b := by omega
  rw [encoded_mod b p ss hb]
  apply Nat.mod_eq_of_lt
  cases p with
  | zero => omega
  | succ k =>
    have bound := encoded_le b k ss hb
    have positive : 0 < b^k := Nat.pow_pos hb
    have room := Nat.mul_le_mul_right (b^k) (show weight ss + 2 ≤ b by omega)
    rw [Nat.add_mul, Nat.two_mul, Nat.mul_comm b] at room
    rw [Nat.pow_succ]
    omega

#print axioms cyclic_eq_encoded

end Fleet687.PackedRows
