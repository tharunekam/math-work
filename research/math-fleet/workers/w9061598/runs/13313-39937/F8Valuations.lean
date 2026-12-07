import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1
import F8Residues

namespace E1052Simultaneous.F8Support
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R3_H2_R1_H1_R1_H2_R1
open E1052Simultaneous.F8Residues

theorem registered_P_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ))
    (hp : Nat.Prime 93461639715357977769163558199606896584051237541638188580280321) (inside : 93461639715357977769163558199606896584051237541638188580280321 ∣ n) (even : 2 ∣ n.factorization 93461639715357977769163558199606896584051237541638188580280321) :
    64 ∣ n.factorization 93461639715357977769163558199606896584051237541638188580280321 ∧ n.factorization 93461639715357977769163558199606896584051237541638188580280321 % 256 ≠ 128 := by
  have cut2 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide +kernel) divides_P_2
  have cut4 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 41) (by decide) (by decide) (by decide +kernel) divides_P_4
  have cut8 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 2113) (by decide) (by decide) (by decide +kernel) divides_P_8
  have cut16 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 97) (by decide) (by decide) (by decide +kernel) divides_P_16
  have cut32 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide +kernel) divides_P_32
  have cut128 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 769) (by decide) (by decide) (by decide +kernel) divides_P_128
  exact ⟨exponent_P _ even cut2 cut4 cut8 cut16 cut32, cut128⟩

theorem registered_R_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ))
    (hp : Nat.Prime 6813678835133) (inside : 6813678835133 ∣ n) (even : 2 ∣ n.factorization 6813678835133) :
    8 ∣ n.factorization 6813678835133 ∧ n.factorization 6813678835133 % 256 ≠ 128 := by
  have cut2 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide +kernel) divides_R_2
  have cut4 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 73) (by decide) (by decide) (by decide +kernel) divides_R_4
  have cut128 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide +kernel) divides_R_128
  exact ⟨exponent_R _ even cut2 cut4, cut128⟩

theorem registered_V_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (small : ∀ q : ℕ, q.Prime → q ∣ n → q < 2223 → q ∈ ({2,3,5,7,19,31,223,607} : Finset ℕ))
    (hp : Nat.Prime 6858383112618019943789085627966716441736433191317) (inside : 6858383112618019943789085627966716441736433191317 ∣ n) (even : 2 ∣ n.factorization 6858383112618019943789085627966716441736433191317) :
    16 ∣ n.factorization 6858383112618019943789085627966716441736433191317 ∧ n.factorization 6858383112618019943789085627966716441736433191317 % 256 ≠ 128 := by
  have cut2 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 41) (by decide) (by decide) (by decide +kernel) divides_V_2
  have cut4 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 281) (by decide) (by decide) (by decide +kernel) divides_V_4
  have cut8 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 17) (by decide) (by decide) (by decide +kernel) divides_V_8
  have cut128 := sieve_2223 hn small hp inside (by norm_num : Nat.Prime 257) (by decide) (by decide) (by decide +kernel) divides_V_128
  exact ⟨exponent_V _ even cut2 cut4 cut8, cut128⟩

end E1052Simultaneous.F8Support
