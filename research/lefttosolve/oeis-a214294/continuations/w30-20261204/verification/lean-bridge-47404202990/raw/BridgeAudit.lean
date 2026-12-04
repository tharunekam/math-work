import DisproofBridge
open OMA.S_oeis_a214294
example : (a 33 ≤ 214) → ¬ (∀ n : ℕ, 17 ≤ n → a n = (n ^ 2 - 12) / 5) := disproof_of_side33_upper_bound
example : (∀ F : Finset (Finset (ℕ × ℕ)), IsPacking 33 F → F.card ≠ 215) → a 33 ≤ 214 := side33_upper_bound_of_no215
example : (∀ F : Finset (Finset (ℕ × ℕ)), IsPacking 33 F → F.card ≠ 215) → ¬ (∀ n : ℕ, 17 ≤ n → a n = (n ^ 2 - 12) / 5) := disproof_of_no215
#print axioms OMA.S_oeis_a214294.disproof_of_side33_upper_bound
#print axioms OMA.S_oeis_a214294.side33_upper_bound_of_no215
#print axioms OMA.S_oeis_a214294.disproof_of_no215
