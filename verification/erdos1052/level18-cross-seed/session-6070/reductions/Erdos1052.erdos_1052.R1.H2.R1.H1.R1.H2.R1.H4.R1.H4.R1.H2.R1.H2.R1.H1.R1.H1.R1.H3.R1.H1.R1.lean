import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
import Mathlib

/-!
# A cofactor sieve at dyadic level 18

For v₂(v₅₃(n)) = 18, write v₅₃(n) = 262144 u with u odd. The first
hypothesis excludes 23 specified divisors of u and a family of divisors
certified by prime witnesses. The second bounds the least prime factor derived
from v₂(n) for exponents surviving those exclusions.

Credit: @tharunekam. The parent dyadic decomposition and unitary-factor lemmas
are due to @rudyschnare-tech.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    n.factorization 53 % 524288 = 262144 →
    (∀ d ∈ ([9, 19, 37, 73, 107, 109, 113, 197, 281, 467, 827, 853, 1033, 1129, 1597, 1613, 1873, 2141, 2307, 2571, 3153, 3651, 3821] : List ℕ),
      n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d) ∧
    (∀ d q : ℕ, q.Prime → q = 524288 * d + 1 → q % 53 = 2 → 9 ∣ q + 1 →
      n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d)

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) →
    n.factorization 53 % 524288 = 262144 →
    padicValNat 2 n % 20 ≠ 10 →
    padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    (∀ p ∈ ({7, 13, 127, 211, 421} : Finset ℕ), p ∣ n) →
    ((∀ d ∈ ([9, 19, 37, 73, 107, 109, 113, 197, 281, 467, 827, 853, 1033, 1129, 1597, 1613, 1873, 2141, 2307, 2571, 3153, 3651, 3821] : List ℕ),
       n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d) ∧
     (∀ d q : ℕ, q.Prime → q = 524288 * d + 1 → q % 53 = 2 → 9 ∣ q + 1 →
       n.factorization 53 % (2 * (262144 * d)) ≠ 262144 * d)) →
    let t := padicValNat 2 n / 2
    let p := (if 3 ∣ t then t / 3 else t).minFac
    p % 8 = 1  → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
  rintro sieve ⟨B, bound⟩
  refine ⟨B, ?_⟩
  intro n hn hS he h20 h28 h4 hs
  exact bound n hn hS he h20 h28 h4 hs (sieve n hn hS he)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
