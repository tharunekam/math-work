import Init

namespace Base17Fermat

/-- Odd part of the generalized Fermat number for the targeted exponents. -/
def cofactor (k : Nat) : Nat := (17^k + 1) / 2

/-- The exponent (17^k - 1)/2 evolves by x ↦ 17x + 8. -/
def index : Nat → Nat
  | 0 => 0
  | k+1 => index k * 17 + 8

theorem power_identity (k : Nat) : 17^k = 2 * index k + 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, ih, index]
    omega

theorem cofactor_eq (k : Nat) : cofactor k = index k + 1 := by
  unfold cofactor
  rw [power_identity]
  omega

/-- Modular exponentiation along the recurrence for the particular Fermat exponent. -/
def residue (m : Nat) : Nat → Nat
  | 0 => 1 % m
  | k+1 => (residue m k ^ 17 * 256) % m

theorem residue_correct (m k : Nat) : residue m k = 2 ^ index k % m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [residue, ih, index, Nat.pow_add, Nat.pow_mul]
    calc
      _ = (((2 ^ index k % m)^17 % m)*(256 % m)) % m := Nat.mul_mod _ _ _
      _ = _ := by rw [← Nat.pow_mod, ← Nat.mul_mod]

theorem fermat_remainder (k : Nat) :
    2^(cofactor k - 1) % cofactor k = residue (cofactor k) k := by
  have h : cofactor k - 1 = index k := by rw [cofactor_eq]; omega
  rw [h, residue_correct]

set_option maxRecDepth 12000
set_option exponentiation.threshold 1024

theorem fingerprint512 : residue (cofactor 512) 512 % 1000000007 = 62667001 := by
  decide +kernel

theorem fingerprint1024 : residue (cofactor 1024) 1024 % 1000000007 = 461315580 := by
  decide +kernel

private theorem ne_one_from_fingerprint {n x : Nat} (h : n % 1000000007 = x)
    (ne : x ≠ 1) : n ≠ 1 := by
  intro eqn
  subst n
  exact ne h.symm

theorem fails512 : 2^(cofactor 512 - 1) % cofactor 512 ≠ 1 := by
  rw [fermat_remainder]
  exact ne_one_from_fingerprint fingerprint512 (by decide)

theorem fails1024 : 2^(cofactor 1024 - 1) % cofactor 1024 ≠ 1 := by
  rw [fermat_remainder]
  exact ne_one_from_fingerprint fingerprint1024 (by decide)

end Base17Fermat
