module
prelude
public import EndpointSieve
public import PowerResidues
public import FiniteCapacity
public import DyadicOrder
public import DirectReturnBounds
public import Init.ByCases
public import Init.Omega

public section
namespace DirectReturnEndpoints
open DirectReturnEndpointSieve DirectReturnPower

/-- The dyadic order survives reduction modulo every divisor greater than two.
Those powers are distinct, so a nontrivial factor cannot lie below the order. -/
theorem prime_of_dyadic {n x k bound : Nat} (positive : 2 ≤ n) (odd : n % 2 = 1)
    (square : n < (bound+1)*(bound+1)) (gap : bound < 2^(k+1))
    (full : squarePow n x (k+1) = 1) (negative : (squarePow n x k + 1) % n = 0) :
    PrimeDivisors n := by
  apply prime_by_sieve positive square
  intro d dlo dhi hd
  have dlarge : 2 < d := by
    by_cases eq : d = 2
    · subst d
      have z := Nat.mod_eq_zero_of_dvd hd
      omega
    · omega
  have phases := transfer hd dlarge full negative
  have shorter : ∀ t, 0 < t → t < 2^(k+1) → x^t % d ≠ 1 := by
    intro t ht hlt
    exact DyadicOrder.no_early_return (by omega) phases.1 phases.2 ht hlt
  have fits := FiniteCapacity.capacity (K := 2^(k+1)) (d := d) (fun i => x^i % d)
    (fun i _ => Nat.mod_lt _ (by omega))
    (by
      intro i hi j hj eq
      by_cases lt : i < j
      · exact False.elim (strictly_separated phases.1 shorter lt hj eq)
      by_cases gt : j < i
      · exact False.elim (strictly_separated phases.1 shorter gt hi eq.symm)
      omega)
  omega

theorem prime18 : PrimeDivisors 210817253377 :=
  prime_of_dyadic (x := 32013175138) (k := 19) (bound := 459148)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

theorem prime24 : PrimeDivisors 3453757685761 :=
  prime_of_dyadic (x := 417990962454) (k := 25) (bound := 1858428)
    (by decide) (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel)

/-- The prime and the two congruences in the direct-return question. -/
def Member (k q : Nat) : Prop :=
  PrimeDivisors q ∧ q % (3 * 2 ^ (k+2)) = 1 ∧ 53 ^ 2 ∣ q+1

private theorem lower {q a : Nat} (prime : PrimeDivisors q)
    (cases : a ≤ q ∨ ∃ d, 1 < d ∧ d < q ∧ d ∣ q) : a ≤ q := by
  rcases cases with h | ⟨d, lo, hi, hd⟩
  · exact h
  · rcases prime.2 d hd with h | h <;> omega

theorem least18 : Member 18 210817253377 ∧ ∀ q, Member 18 q → 210817253377 ≤ q :=
  ⟨⟨prime18, DirectReturnBounds.endpoint18⟩, fun q h =>
    lower h.1 (DirectReturnBounds.level18 q h.2.1 h.2.2)⟩

theorem least24 : Member 24 3453757685761 ∧ ∀ q, Member 24 q → 3453757685761 ≤ q :=
  ⟨⟨prime24, DirectReturnBounds.endpoint24⟩, fun q h =>
    lower h.1 (DirectReturnBounds.level24 q h.2.1 h.2.2)⟩

end DirectReturnEndpoints
