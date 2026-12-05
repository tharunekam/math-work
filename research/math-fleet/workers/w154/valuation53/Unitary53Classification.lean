import Unitary53Levels
import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3_H1_R1

/-! Combine the published split at 18 and the exclusion at 22 with the
modular certificates at 19, 20 and 21. The first two of those certificates
use the witnesses previously given by @betaww in upstream PR 89869. -/
namespace Unitary53Classification

/-- The repeated exponent has dyadic valuation 18 or at least 23 under the
hypotheses of the published repeated-53 restriction. -/
theorem eighteen_or_at_least_twenty_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (multiple : 4096 ∣ n.factorization 53) (four : padicValNat 2 n % 4 = 2)
    (three : 3 ∣ padicValNat 2 n) (thirteen : 13 ∣ n)
    (residues : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 →
      p % 3 = 1 ∧ p % 5 ≠ 4) :
    n.factorization 53 % 524288 = 262144 ∨ 8388608 ∣ n.factorization 53 := by
  rcases OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3_H1_R1.split_two_adic
      h unique multiple four with early | higher
  · exact Or.inl early
  right
  have excludes := Repeated53Levels.unitary_twelve_levels h unique residues
  have h19 : n.factorization 53 % 1048576 ≠ 524288 := excludes 19 (by decide)
  have h20 : n.factorization 53 % 2097152 ≠ 1048576 := excludes 20 (by decide)
  have h21 : n.factorization 53 % 4194304 ≠ 2097152 := excludes 21 (by decide)
  have old := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3.v53_restrictions
    h unique multiple four three thirteen residues
  clear * - higher h19 h20 h21 old
  omega

end Unitary53Classification
