import MultiSectorCoefficient
import MultiSectorCoefficientIdentity

/-! Uniform bounds for any factor system of the odd-index numbers A^t+1. -/
namespace MultiSectorCoefficientFinite

set_option exponentiation.threshold 300000

open MultiSectorCoefficientIdentity

/-- The sole hypothesis on the factor family is its ordinary odd-divisor
factorization. All exponent lists, their degrees, their distinctness and the
Möbius cancellations are established by the certificate, for every odd n≤999. -/
theorem factor_bounds {A n : Nat} (hA : 3 ≤ A) (odd : n%2=1) (limit : n≤999)
    (f : Nat → Nat)
    (factor : ∀ t ∈ positive n ++ negative n, ((divisors t).map f).prod = A^t+1) :
    (A-2)*A^(totient n) ≤ (A-1)*f n ∧ (A-2)*f n ≤ (A-1)*A^(totient n) := by
  obtain ⟨nd, idx⟩ := indices_spec odd limit
  have hp : (positive n).Nodup := nd.sublist (List.sublist_append_left ..)
  have hn : (negative n).Nodup := nd.sublist (List.sublist_append_right ..)
  exact MultiSectorCoefficient.uniform hA (positive n) (negative n) hp hn
    (fun t ht => (idx t (List.mem_append_left _ ht)).1)
    (fun t ht => (idx t (List.mem_append_right _ ht)).1)
    (factor_identity A f odd limit factor).symm (degree_balance odd limit).symm

/-- On the level-18 base, all deficits strictly below the level supply a
strict lower coefficient estimate even when the sector polynomial is below
its leading monomial. -/
theorem level18_lower {n D : Nat} (odd : n%2=1) (limit : n≤999) (hD : D<2^18)
    (f : Nat → Nat) (factor : ∀ t ∈ positive n ++ negative n,
      ((divisors t).map f).prod = (53^(2^18))^t+1) :
    (53^D-1)*((53^(2^18))^(totient n)) < 53^D*f n := by
  have base : 3 ≤ 53^(2^18) := Nat.le_trans (by decide : 3 ≤ 53^1)
    (Nat.pow_le_pow_right (by decide : 0<53) (by decide : 1 ≤ 2^18))
  exact MultiSectorCoefficient.strict_lower hD (factor_bounds base odd limit f factor).1

end MultiSectorCoefficientFinite
