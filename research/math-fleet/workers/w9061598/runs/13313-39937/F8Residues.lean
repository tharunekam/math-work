prelude
import Init.Data.Nat.Dvd
import Init.Data.Nat.Gcd
import Init.Omega

namespace E1052Simultaneous.F8Residues

theorem divides_P_2 : 17 ∣ (93461639715357977769163558199606896584051237541638188580280321 : Nat) ^ 2 + 1 := by decide +kernel
theorem divides_P_4 : 41 ∣ (93461639715357977769163558199606896584051237541638188580280321 : Nat) ^ 4 + 1 := by decide +kernel
theorem divides_P_8 : 2113 ∣ (93461639715357977769163558199606896584051237541638188580280321 : Nat) ^ 8 + 1 := by decide +kernel
theorem divides_P_16 : 97 ∣ (93461639715357977769163558199606896584051237541638188580280321 : Nat) ^ 16 + 1 := by decide +kernel
theorem divides_P_32 : 257 ∣ (93461639715357977769163558199606896584051237541638188580280321 : Nat) ^ 32 + 1 := by decide +kernel
theorem divides_P_128 : 769 ∣ (93461639715357977769163558199606896584051237541638188580280321 : Nat) ^ 128 + 1 := by decide +kernel

theorem exponent_P (e : Nat) (even : 2 ∣ e) (h2 : e % 4 ≠ 2) (h4 : e % 8 ≠ 4) (h8 : e % 16 ≠ 8) (h16 : e % 32 ≠ 16) (h32 : e % 64 ≠ 32) : 64 ∣ e := by omega

theorem divides_R_2 : 17 ∣ (6813678835133 : Nat) ^ 2 + 1 := by decide +kernel
theorem divides_R_4 : 73 ∣ (6813678835133 : Nat) ^ 4 + 1 := by decide +kernel
theorem divides_R_128 : 257 ∣ (6813678835133 : Nat) ^ 128 + 1 := by decide +kernel

theorem exponent_R (e : Nat) (even : 2 ∣ e) (h2 : e % 4 ≠ 2) (h4 : e % 8 ≠ 4) : 8 ∣ e := by omega

theorem divides_V_2 : 41 ∣ (6858383112618019943789085627966716441736433191317 : Nat) ^ 2 + 1 := by decide +kernel
theorem divides_V_4 : 281 ∣ (6858383112618019943789085627966716441736433191317 : Nat) ^ 4 + 1 := by decide +kernel
theorem divides_V_8 : 17 ∣ (6858383112618019943789085627966716441736433191317 : Nat) ^ 8 + 1 := by decide +kernel
theorem divides_V_128 : 257 ∣ (6858383112618019943789085627966716441736433191317 : Nat) ^ 128 + 1 := by decide +kernel

theorem exponent_V (e : Nat) (even : 2 ∣ e) (h2 : e % 4 ≠ 2) (h4 : e % 8 ≠ 4) (h8 : e % 16 ≠ 8) : 16 ∣ e := by omega

#print axioms exponent_P
#print axioms exponent_R
#print axioms exponent_V
end E1052Simultaneous.F8Residues
