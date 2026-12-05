import Unitary53Classification
import Unitary53Seed23

/-! At level 23 the seed prime 970157363036161 leads through 7333, 193 and
97 to a forced square divisor 7². The modular certificate uses the published
Lucas and modular powering method credited in `Repeated53Levels`. -/

namespace Unitary53Level23

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1
  (fac_one mem_pf odd_dvd single_dvd)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R3_H4_R1_H1_R3
  (chain_step)

/-- Only the unique repeated odd prime hypothesis is required for this exclusion. -/
theorem excludes_twenty_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53) :
    n.factorization 53 % 16777216 ≠ 8388608 := by
  intro level
  have hn := h.2.ne'
  have hq := seed_dvd_of_level h level
  have h7333 : 7333 ∣ n := chain_step h unique seed_prime (by decide) (by decide) hq
    (by norm_num) (by decide) (by decide)
  have h193 : 193 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h7333
    (by norm_num) (by decide) (by decide)
  have h97 : 97 ∣ n := chain_step h unique (by norm_num) (by decide) (by decide) h193
    (by norm_num) (by decide) (by decide)
  have h97pf := mem_pf hn (by norm_num : Nat.Prime 97) h97
  have form := single_dvd h h97pf
  rw [fac_one hn unique h97pf (by decide) (by decide), pow_one] at form
  have square : 7^2 ∣ n := odd_dvd (by decide : Nat.Coprime (7^2) 2)
    ((by decide : 7^2 ∣ 1+97).trans form)
  exact (by decide : 7 ≠ 53) ((unique 7).mp ⟨by norm_num, by decide, square⟩)

/-- Combine the unconditional level-23 exclusion with the prior regional
certificates for levels 12 through 22. -/
theorem eighteen_or_at_least_twenty_four {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 53)
    (multiple : 4096 ∣ n.factorization 53) (four : padicValNat 2 n % 4 = 2)
    (three : 3 ∣ padicValNat 2 n) (thirteen : 13 ∣ n)
    (residues : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ≠ 5 → p ≠ 53 →
      p % 3 = 1 ∧ p % 5 ≠ 4) :
    n.factorization 53 % 524288 = 262144 ∨ 16777216 ∣ n.factorization 53 := by
  have split := Unitary53Classification.eighteen_or_at_least_twenty_three
    h unique multiple four three thirteen residues
  have exclude := excludes_twenty_three h unique
  clear * - split exclude
  omega

end Unitary53Level23
