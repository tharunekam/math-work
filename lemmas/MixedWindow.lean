import MixedRows

namespace MixedResidual

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

private theorem block_1_0 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([131, 139, 163, 179, 211, 227, 251, 283, 307, 331, 347, 379, 419, 443] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_131 h only hb om single
  · exact forbid_139 h only hb om single
  · exact forbid_163 h only hb om single
  · exact forbid_179 h only hb om single
  · exact forbid_211 h only hb om single
  · exact forbid_227 h only hb om single
  · exact forbid_251 h only hb om single
  · exact forbid_283 h only hb om single
  · exact forbid_307 h only hb om single
  · exact forbid_331 h only hb om single
  · exact forbid_347 h only hb om single
  · exact forbid_379 h only hb om single
  · exact forbid_419 h only hb om single
  · exact forbid_443 h only hb om single
private theorem block_1_1 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([467, 491, 499, 523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_467 h only hb om single
  · exact forbid_491 h only hb om single
  · exact forbid_499 h only hb om single
  · exact forbid_523 h only hb om single
  · exact forbid_547 h only hb om single
  · exact forbid_563 h only hb om single
  · exact forbid_571 h only hb om single
  · exact forbid_587 h only hb om single
  · exact forbid_619 h only hb om single
  · exact forbid_643 h only hb om single
  · exact forbid_659 h only hb om single
  · exact forbid_683 h only hb om single
  · exact forbid_691 h only hb om single
  · exact forbid_739 h only hb om single
private theorem block_1_2 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([787, 811, 827, 859, 883, 907, 947, 971, 1019, 1051, 1091, 1123, 1163, 1171] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_787 h only hb om single
  · exact forbid_811 h only hb om single
  · exact forbid_827 h only hb om single
  · exact forbid_859 h only hb om single
  · exact forbid_883 h only hb om single
  · exact forbid_907 h only hb om single
  · exact forbid_947 h only hb om single
  · exact forbid_971 h only hb om single
  · exact forbid_1019 h only hb om single
  · exact forbid_1051 h only hb om single
  · exact forbid_1091 h only hb om single
  · exact forbid_1123 h only hb om single
  · exact forbid_1163 h only hb om single
  · exact forbid_1171 h only hb om single
private theorem block_1_3 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([1187, 1259, 1283, 1291, 1307, 1427, 1451, 1459, 1483, 1499, 1523, 1531, 1571, 1579] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_1187 h only hb om single
  · exact forbid_1259 h only hb om single
  · exact forbid_1283 h only hb om single
  · exact forbid_1291 h only hb om single
  · exact forbid_1307 h only hb om single
  · exact forbid_1427 h only hb om single
  · exact forbid_1451 h only hb om single
  · exact forbid_1459 h only hb om single
  · exact forbid_1483 h only hb om single
  · exact forbid_1499 h only hb om single
  · exact forbid_1523 h only hb om single
  · exact forbid_1531 h only hb om single
  · exact forbid_1571 h only hb om single
  · exact forbid_1579 h only hb om single
private theorem block_1_4 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([1619, 1627, 1667, 1699, 1723, 1747, 1787, 1811, 1867, 1907, 1931, 1979, 1987, 2003] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_1619 h only hb om single
  · exact forbid_1627 h only hb om single
  · exact forbid_1667 h only hb om single
  · exact forbid_1699 h only hb om single
  · exact forbid_1723 h only hb om single
  · exact forbid_1747 h only hb om single
  · exact forbid_1787 h only hb om single
  · exact forbid_1811 h only hb om single
  · exact forbid_1867 h only hb om single
  · exact forbid_1907 h only hb om single
  · exact forbid_1931 h only hb om single
  · exact forbid_1979 h only hb om single
  · exact forbid_1987 h only hb om single
  · exact forbid_2003 h only hb om single
private theorem block_1_5 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([2011, 2027, 2083, 2099, 2131, 2179, 2203, 2243, 2251, 2267, 2339, 2347, 2371, 2411] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_2011 h only hb om single
  · exact forbid_2027 h only hb om single
  · exact forbid_2083 h only hb om single
  · exact forbid_2099 h only hb om single
  · exact forbid_2131 h only hb om single
  · exact forbid_2179 h only hb om single
  · exact forbid_2203 h only hb om single
  · exact forbid_2243 h only hb om single
  · exact forbid_2251 h only hb om single
  · exact forbid_2267 h only hb om single
  · exact forbid_2339 h only hb om single
  · exact forbid_2347 h only hb om single
  · exact forbid_2371 h only hb om single
  · exact forbid_2411 h only hb om single
private theorem block_1_6 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([2459, 2467, 2531, 2539, 2579, 2683, 2699, 2707, 2731, 2803, 2819, 2843, 2851, 2939] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_2459 h only hb om single
  · exact forbid_2467 h only hb om single
  · exact forbid_2531 h only hb om single
  · exact forbid_2539 h only hb om single
  · exact forbid_2579 h only hb om single
  · exact forbid_2683 h only hb om single
  · exact forbid_2699 h only hb om single
  · exact forbid_2707 h only hb om single
  · exact forbid_2731 h only hb om single
  · exact forbid_2803 h only hb om single
  · exact forbid_2819 h only hb om single
  · exact forbid_2843 h only hb om single
  · exact forbid_2851 h only hb om single
  · exact forbid_2939 h only hb om single
private theorem block_1_7 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([2963, 2971, 3011, 3019, 3067, 3083, 3163, 3187, 3203, 3251, 3259, 3299, 3307, 3323] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_2963 h only hb om single
  · exact forbid_2971 h only hb om single
  · exact forbid_3011 h only hb om single
  · exact forbid_3019 h only hb om single
  · exact forbid_3067 h only hb om single
  · exact forbid_3083 h only hb om single
  · exact forbid_3163 h only hb om single
  · exact forbid_3187 h only hb om single
  · exact forbid_3203 h only hb om single
  · exact forbid_3251 h only hb om single
  · exact forbid_3259 h only hb om single
  · exact forbid_3299 h only hb om single
  · exact forbid_3307 h only hb om single
  · exact forbid_3323 h only hb om single
private theorem block_1_8 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([3331, 3347, 3371, 3467, 3491, 3499, 3539, 3547, 3571, 3643, 3659, 3691, 3739, 3779] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_3331 h only hb om single
  · exact forbid_3347 h only hb om single
  · exact forbid_3371 h only hb om single
  · exact forbid_3467 h only hb om single
  · exact forbid_3491 h only hb om single
  · exact forbid_3499 h only hb om single
  · exact forbid_3539 h only hb om single
  · exact forbid_3547 h only hb om single
  · exact forbid_3571 h only hb om single
  · exact forbid_3643 h only hb om single
  · exact forbid_3659 h only hb om single
  · exact forbid_3691 h only hb om single
  · exact forbid_3739 h only hb om single
  · exact forbid_3779 h only hb om single
private theorem block_1_9 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (only : Supported n) (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hr : r ∣ k) (member : r ∈ ([3803, 3851, 3907, 3923, 3931, 3947, 4003, 4019, 4027, 4051, 4091] : List ℕ)) : False := by
  have single : r ∣ m := hr.trans (eqn ▸ dvd_mul_left k 1)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact forbid_3803 h only hb om single
  · exact forbid_3851 h only hb om single
  · exact forbid_3907 h only hb om single
  · exact forbid_3923 h only hb om single
  · exact forbid_3931 h only hb om single
  · exact forbid_3947 h only hb om single
  · exact forbid_4003 h only hb om single
  · exact forbid_4019 h only hb om single
  · exact forbid_4027 h only hb om single
  · exact forbid_4051 h only hb om single
  · exact forbid_4091 h only hb om single
private def blocks_1 : List (List ℕ) := [[131, 139, 163, 179, 211, 227, 251, 283, 307, 331, 347, 379, 419, 443], [467, 491, 499, 523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739], [787, 811, 827, 859, 883, 907, 947, 971, 1019, 1051, 1091, 1123, 1163, 1171], [1187, 1259, 1283, 1291, 1307, 1427, 1451, 1459, 1483, 1499, 1523, 1531, 1571, 1579], [1619, 1627, 1667, 1699, 1723, 1747, 1787, 1811, 1867, 1907, 1931, 1979, 1987, 2003], [2011, 2027, 2083, 2099, 2131, 2179, 2203, 2243, 2251, 2267, 2339, 2347, 2371, 2411], [2459, 2467, 2531, 2539, 2579, 2683, 2699, 2707, 2731, 2803, 2819, 2843, 2851, 2939], [2963, 2971, 3011, 3019, 3067, 3083, 3163, 3187, 3203, 3251, 3259, 3299, 3307, 3323], [3331, 3347, 3371, 3467, 3491, 3499, 3539, 3547, 3571, 3643, 3659, 3691, 3739, 3779], [3803, 3851, 3907, 3923, 3931, 3947, 4003, 4019, 4027, 4051, 4091]]

private def properDivisors : Array ℕ := #[0, 0, 0, 3, 5, 0, 3, 0, 0, 3, 0, 7, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 11, 3, 7, 0, 3, 0, 5, 3, 0, 7, 3, 5, 0, 3, 13, 0, 3, 17, 0, 3, 0, 5, 3, 7, 0, 3, 5, 13, 3, 0, 7, 3, 0, 11, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 13, 0, 3, 5, 0, 3, 0, 23, 3, 0, 0, 3, 7, 5, 3, 17, 0, 3, 5, 7, 3, 19, 0, 3, 11, 0, 3, 0, 5, 3, 23, 0, 3, 5, 0, 3, 29, 0, 3, 13, 7, 3, 0, 5, 3, 0, 11, 3, 5, 17, 3, 0, 13, 3, 7, 0, 3, 11, 5, 3, 0, 7, 3, 5, 0, 3, 17, 31, 3, 0, 0, 3, 0, 5, 3, 7, 23, 3, 5, 11, 3, 0, 7, 3, 0, 0, 3, 0, 5, 3, 11, 13, 3, 5, 29, 3, 7, 19, 3, 23, 17, 3, 0, 5, 3, 0, 0, 3, 5, 0, 3, 0, 11, 3, 0, 0, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 31, 13, 3, 0, 5, 3, 19, 0, 3, 5, 0, 3, 37, 0, 3, 41, 7, 3, 0, 5, 3, 0, 17, 3, 5, 19, 3, 11, 0, 3, 7, 31, 3, 0, 5, 3, 0, 7, 3, 5, 13, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 7, 29, 3, 5, 0, 3, 0, 7, 3, 11, 0, 3, 19, 5, 3, 13, 0, 3, 5, 0, 3, 7, 17, 3, 0, 0, 3, 0, 5, 3, 29, 11, 3, 5, 23, 3, 0, 0, 3, 17, 0, 3, 7, 5, 3, 0, 41, 3, 5, 7, 3, 0, 0, 3, 13, 47, 3, 23, 5, 3, 0, 0, 3, 5, 11, 3, 0, 13, 3, 19, 7, 3, 37, 5, 3, 11, 0, 3, 5, 0, 3, 0, 0, 3, 7, 0, 3, 41, 5, 3, 17, 7, 3, 5, 0, 3, 0, 11, 3, 0, 0, 3, 47, 5, 3, 7, 13, 3, 5, 37, 3, 0, 7, 3, 0, 0, 3, 29, 5, 3, 0, 0, 3, 5, 17, 3, 7, 0, 3, 0, 11, 3, 13, 5, 3, 31, 43, 3, 5, 0, 3, 11, 0, 3, 0, 13, 3, 7, 5, 3, 0, 0, 3, 5, 7, 3, 0, 0, 3, 0, 0, 3, 0, 5, 3, 0, 31, 3, 5, 41, 3, 13, 23, 3, 11, 7, 3, 0, 5, 3, 0, 0, 3, 5, 13, 3, 0, 0, 3, 7, 0, 3, 17, 5, 3, 23, 7, 3, 5, 0, 3, 0, 19, 3, 29, 0, 3, 11, 5, 3, 7, 0, 3, 5, 53, 3, 0, 7, 3, 0, 37, 3, 43, 5, 3, 0, 17, 3, 5, 11, 3, 7, 0, 3, 0, 0, 3, 0, 5, 3, 11, 23, 3, 5, 0, 3, 0, 0, 3, 13, 0, 3, 7, 5, 3, 0]

private def checkedIndex (j : ℕ) : Bool :=
  let r := 8*j+3
  let f := properDivisors[j]?.getD 0
  decide (r ≤ 127 ∨ (2 ≤ f ∧ f < r ∧ r % f = 0) ∨ r ∈ ([2659] : List ℕ) ∨ (blocks_1).any (fun b => r ∈ b) = true)

private def checkedBlock (b : ℕ) : Bool :=
  (List.range 16).all (fun i => checkedIndex (16*b+i))

private theorem blockCheck_0 : checkedBlock 0 = true := by decide +kernel
private theorem blockCheck_1 : checkedBlock 1 = true := by decide +kernel
private theorem blockCheck_2 : checkedBlock 2 = true := by decide +kernel
private theorem blockCheck_3 : checkedBlock 3 = true := by decide +kernel
private theorem blockCheck_4 : checkedBlock 4 = true := by decide +kernel
private theorem blockCheck_5 : checkedBlock 5 = true := by decide +kernel
private theorem blockCheck_6 : checkedBlock 6 = true := by decide +kernel
private theorem blockCheck_7 : checkedBlock 7 = true := by decide +kernel
private theorem blockCheck_8 : checkedBlock 8 = true := by decide +kernel
private theorem blockCheck_9 : checkedBlock 9 = true := by decide +kernel
private theorem blockCheck_10 : checkedBlock 10 = true := by decide +kernel
private theorem blockCheck_11 : checkedBlock 11 = true := by decide +kernel
private theorem blockCheck_12 : checkedBlock 12 = true := by decide +kernel
private theorem blockCheck_13 : checkedBlock 13 = true := by decide +kernel
private theorem blockCheck_14 : checkedBlock 14 = true := by decide +kernel
private theorem blockCheck_15 : checkedBlock 15 = true := by decide +kernel
private theorem blockCheck_16 : checkedBlock 16 = true := by decide +kernel
private theorem blockCheck_17 : checkedBlock 17 = true := by decide +kernel
private theorem blockCheck_18 : checkedBlock 18 = true := by decide +kernel
private theorem blockCheck_19 : checkedBlock 19 = true := by decide +kernel
private theorem blockCheck_20 : checkedBlock 20 = true := by decide +kernel
private theorem blockCheck_21 : checkedBlock 21 = true := by decide +kernel
private theorem blockCheck_22 : checkedBlock 22 = true := by decide +kernel
private theorem blockCheck_23 : checkedBlock 23 = true := by decide +kernel
private theorem blockCheck_24 : checkedBlock 24 = true := by decide +kernel
private theorem blockCheck_25 : checkedBlock 25 = true := by decide +kernel
private theorem blockCheck_26 : checkedBlock 26 = true := by decide +kernel
private theorem blockCheck_27 : checkedBlock 27 = true := by decide +kernel
private theorem blockCheck_28 : checkedBlock 28 = true := by decide +kernel
private theorem blockCheck_29 : checkedBlock 29 = true := by decide +kernel
private theorem blockCheck_30 : checkedBlock 30 = true := by decide +kernel
private theorem blockCheck_31 : checkedBlock 31 = true := by decide +kernel

private theorem checked_at {j : ℕ} (hj : j < 512) : checkedIndex j = true := by
  let b := j/16
  let i := j%16
  have hb : b < 32 := by dsimp [b]; omega
  have hi : i < 16 := Nat.mod_lt _ (by decide)
  have member : b ∈ (List.range 32) := List.mem_range.mpr hb
  change b ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ) at member
  have allBlocks : ∀ a ∈ ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31] : List ℕ), checkedBlock a = true := by
    simp only [List.forall_mem_cons]
    exact ⟨blockCheck_0, blockCheck_1, blockCheck_2, blockCheck_3, blockCheck_4, blockCheck_5, blockCheck_6, blockCheck_7, blockCheck_8, blockCheck_9, blockCheck_10, blockCheck_11, blockCheck_12, blockCheck_13, blockCheck_14, blockCheck_15, blockCheck_16, blockCheck_17, blockCheck_18, blockCheck_19, blockCheck_20, blockCheck_21, blockCheck_22, blockCheck_23, blockCheck_24, blockCheck_25, blockCheck_26, blockCheck_27, blockCheck_28, blockCheck_29, blockCheck_30, blockCheck_31, fun _ h => (List.not_mem_nil h).elim⟩
  have check := List.all_eq_true.mp (allBlocks b member) i (List.mem_range.mpr hi)
  have eqn : 16*b+i = j := by dsimp [b, i]; omega
  simpa only [eqn] using check

theorem possible_1 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 1*k)
    (hp : r.Prime) (hr : r ∣ k) (lo : 127 < r) (hi : r ≤ 4096) (res : r % 8 = 3) :
    r ∈ ([2659] : List ℕ) := by
  let j := r / 8
  have hj : j < 512 := by dsimp [j]; omega
  have heq : 8*j+3 = r := by dsimp [j]; omega
  let f := properDivisors[j]?.getD 0
  have hc := checked_at hj
  change decide (8*j+3 ≤ 127 ∨ (2 ≤ f ∧ f < 8*j+3 ∧ (8*j+3) % f = 0) ∨ 8*j+3 ∈ ([2659] : List ℕ) ∨ (blocks_1).any (fun b => 8*j+3 ∈ b) = true) = true at hc
  rw [heq] at hc
  rcases of_decide_eq_true hc with a | a | ok | incl
  · omega
  · obtain ⟨lower, upper, divisible⟩ := a
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero divisible) with eq | eq <;> omega
  · exact ok
  obtain ⟨b,member,has⟩ := List.any_eq_true.mp incl
  have rb := of_decide_eq_true has
  simp only [blocks_1, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (block_1_0 h only hb om eqn hr rb).elim
  · exact (block_1_1 h only hb om eqn hr rb).elim
  · exact (block_1_2 h only hb om eqn hr rb).elim
  · exact (block_1_3 h only hb om eqn hr rb).elim
  · exact (block_1_4 h only hb om eqn hr rb).elim
  · exact (block_1_5 h only hb om eqn hr rb).elim
  · exact (block_1_6 h only hb om eqn hr rb).elim
  · exact (block_1_7 h only hb om eqn hr rb).elim
  · exact (block_1_8 h only hb om eqn hr rb).elim
  · exact (block_1_9 h only hb om eqn hr rb).elim


theorem possible_single {n m r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (hp : r.Prime) (hr : r ∣ m)
    (lo : 127 < r) (hi : r ≤ 4096) (res : r % 8 = 3) : r ∈ ([2659] : List ℕ) :=
  possible_1 h only hb om (one_mul m).symm hp hr lo hi res

theorem possible_2657 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 2657*k)
    (hp : r.Prime) (hr : r ∣ k) (lo : 127 < r) (hi : r ≤ 4096) (res : r % 8 = 3) :
    r ∈ ([2659] : List ℕ) :=
  possible_single h only hb om hp (hr.trans (eqn ▸ dvd_mul_left k 2657)) lo hi res

theorem possible_3761 {n m k r : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (only : Supported n)
    (hb : n.factorization 2 = 2*m) (om : Odd m) (eqn : m = 3761*k)
    (hp : r.Prime) (hr : r ∣ k) (lo : 127 < r) (hi : r ≤ 4096) (res : r % 8 = 3) :
    r ∈ ([] : List ℕ) := by
  have onlyCandidate := possible_single h only hb om hp (hr.trans (eqn ▸ dvd_mul_left k 3761)) lo hi res
  have er : r = 2659 := List.mem_singleton.mp onlyCandidate
  subst r
  exact (forbid_10000499 h only hb om (eqn ▸ Nat.mul_dvd_mul_left 3761 hr)).elim
#print axioms possible_single
#print axioms possible_2657
#print axioms possible_3761
#print axioms square_2659

end MixedResidual
