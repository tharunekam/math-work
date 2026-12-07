module
import Init
public section

namespace MathFleet.W406.Doubling

/-- Test the consecutive powers of two while their products stay within the inclusive bound. -/
def scan (upper : Nat) (test : Nat → Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | remaining + 1, k, product =>
    if product ≤ upper then
      test k (product - 1) && scan upper test remaining (k + 1) (2 * product)
    else true

private theorem seed_le (seed d : Nat) : seed ≤ 2^d * seed := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ (show seed ≤ 2 * seed by omega))

/-- Every in-range candidate seen by the bounded-power statement passed its concrete check. -/
theorem sound (upper : Nat) (test : Nat → Nat → Bool)
    {fuel start seed d : Nat} (passed : scan upper test fuel start seed = true)
    (within : d < fuel) (bounded : 2^d * seed ≤ upper) :
    test (start + d) (2^d * seed - 1) = true := by
  induction fuel generalizing start seed d with
  | zero => omega
  | succ fuel ih =>
    have active : seed ≤ upper := Nat.le_trans (seed_le seed d) bounded
    obtain ⟨here,rest⟩ : test start (seed - 1) = true ∧
        scan upper test fuel (start + 1) (2 * seed) = true := by
      simpa only [scan, if_pos active, Bool.and_eq_true] using passed
    cases d with
    | zero => simpa using here
    | succ d =>
      have productEq : 2^(d+1) * seed = 2^d * (2 * seed) := by
        rw [Nat.pow_succ, Nat.mul_assoc]
      have child := ih (start := start + 1) (seed := 2 * seed) (d := d) rest
        (by omega) (productEq ▸ bounded)
      rw [productEq]
      have indexEq : start + (d + 1) = start + 1 + d := by omega
      rw [indexEq]
      exact child

/-- Start at k=1. The first accepted product is 2b and the original value is 2^k b−1. -/
theorem sound_from_one (upper : Nat) (test : Nat → Nat → Bool) {fuel b k : Nat}
    (passed : scan upper test fuel 1 (2*b) = true) (positive : 1 ≤ k)
    (within : k < fuel + 1) (bounded : 2^k * b ≤ upper) :
    test k (2^k*b - 1) = true := by
  obtain ⟨d,rfl⟩ : ∃ d, k = d+1 := ⟨k-1, by omega⟩
  have productEq : 2^(d+1) * b = 2^d * (2*b) := by rw [Nat.pow_succ,Nat.mul_assoc]
  have checked := sound upper test (start := 1) (seed := 2*b) (d := d)
    passed (by omega) (productEq ▸ bounded)
  simpa only [productEq, Nat.add_comm 1 d] using checked

end MathFleet.W406.Doubling
#print axioms MathFleet.W406.Doubling.sound
#print axioms MathFleet.W406.Doubling.sound_from_one
