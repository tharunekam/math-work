module
prelude
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Order.Interval.Finset.Nat

/-! Exact canonical definitions and the original candidate structure. -/
@[expose] public section
namespace Erdos1052

/-- A proper unitary divisor of $n$ is a divisor $d$ of $n$
such that $d$ is coprime to $n/d$, and $d < n$. -/
def properUnitaryDivisors (n : ℕ) : Finset ℕ :=
  {d ∈ Finset.Ico 1 n | d ∣ n ∧ d.Coprime (n / d)}

/-- A number $n > 0$ is a unitary perfect number if it is the sum of its proper unitary divisors. -/
def IsUnitaryPerfect (n : ℕ) : Prop :=
  ∑ i ∈ properUnitaryDivisors n, i = n ∧ 0 < n

end Erdos1052

namespace Force8191Supply
def P (n : ℕ) : Finset ℕ := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({41} : Finset ℕ))
def core : Finset ℕ := {3,5,7,13,127,163,1303,3301,3361}
def terminals : Finset ℕ := {1303,3301,3361}
def outside (n : ℕ) : Finset ℕ := P n \ core
def caps : List ℕ := [1,1303,3301,3361,1303*3301,1303*3361,3301*3361,1303*3301*3361]

structure OutsideData (n : ℕ) : Prop where
  ordinary : ∀ q ∈ P n, q.Prime ∧ q ≠ 2 ∧ q ≠ 41 ∧ q ∣ n
  base : core ⊆ P n
  balance : (2^(padicValNat 2 n)+1)*(1+41^(n.factorization 41))*
      (∏ p ∈ P n, (p+1)) = 2^(padicValNat 2 n + 1)*41^(n.factorization 41)*(∏ p ∈ P n,p)
  large : ∀ p ∈ outside n, 5641 < p
  child : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 41 → ∀ p ∈ P n, q ∣ p+1 → q ∈ P n
  unique_supplier : ∀ q ∈ P n, ∀ p ∈ P n, ∀ p' ∈ P n, q ∣ p+1 → q ∣ p'+1 → p=p'
  edge_bound : ∀ p ∈ outside n, ∀ q ∈ outside n, q ∣ p+1 → 2*q ≤ p+1
  leaf_form : ∀ p ∈ outside n, (∀ q ∈ outside n, ¬ q ∣ p+1) →
      ∃ b c C : ℕ, 1 ≤ b ∧ C ∈ caps ∧ p+1 = 2^b*41^c*C


end Force8191Supply
