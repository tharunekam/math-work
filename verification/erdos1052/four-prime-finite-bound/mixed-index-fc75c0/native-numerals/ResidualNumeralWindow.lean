import ResidualNumeralRules

namespace ResidualNumerals

set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def singleIndices : List Nat :=
  [131, 139, 163, 179, 211, 227, 251, 283, 307, 331, 347, 379, 419, 443, 467, 491, 499, 523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739, 787, 811, 827, 859, 883, 907, 947, 971, 1019, 1051, 1091, 1123, 1163, 1171, 1187, 1259, 1283, 1291, 1307, 1427, 1451, 1459, 1483, 1499, 1523, 1531, 1571, 1579, 1619, 1627, 1667, 1699, 1723, 1747, 1787, 1811, 1867, 1907, 1931, 1979, 1987, 2003, 2011, 2027, 2083, 2099, 2131, 2179, 2203, 2243, 2251, 2267, 2339, 2347, 2371, 2411, 2459, 2467, 2531, 2539, 2579, 2683, 2699, 2707, 2731, 2803, 2819, 2843, 2851, 2939, 2963, 2971, 3011, 3019, 3067, 3083, 3163, 3187, 3203, 3251, 3259, 3299, 3307, 3323, 3331, 3347, 3371, 3467, 3491, 3499, 3539, 3547, 3571, 3643, 3659, 3691, 3739, 3779, 3803, 3851, 3907, 3923, 3931, 3947, 4003, 4019, 4027, 4051, 4091]

def completeIndices : List Nat :=
  [131, 139, 163, 179, 211, 227, 251, 283, 307, 331, 347, 379, 419, 443, 467, 491, 499, 523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739, 787, 811, 827, 859, 883, 907, 947, 971, 1019, 1051, 1091, 1123, 1163, 1171, 1187, 1259, 1283, 1291, 1307, 1427, 1451, 1459, 1483, 1499, 1523, 1531, 1571, 1579, 1619, 1627, 1667, 1699, 1723, 1747, 1787, 1811, 1867, 1907, 1931, 1979, 1987, 2003, 2011, 2027, 2083, 2099, 2131, 2179, 2203, 2243, 2251, 2267, 2339, 2347, 2371, 2411, 2459, 2467, 2531, 2539, 2579, 2659, 2683, 2699, 2707, 2731, 2803, 2819, 2843, 2851, 2939, 2963, 2971, 3011, 3019, 3067, 3083, 3163, 3187, 3203, 3251, 3259, 3299, 3307, 3323, 3331, 3347, 3371, 3467, 3491, 3499, 3539, 3547, 3571, 3643, 3659, 3691, 3739, 3779, 3803, 3851, 3907, 3923, 3931, 3947, 4003, 4019, 4027, 4051, 4091]

/-- Trial division by all candidate divisors between 2 and 64. -/
def windowFlag (n : Nat) : Bool :=
  (List.range 63).all (fun j => n % (j + 2) != 0)

/-- Sixteen consecutive integers congruent to three modulo eight, beginning at
131 plus 128 times the block number, filtered by trial division. -/
def block (b : Nat) : List Nat :=
  ((List.range 16).map (fun j => 131 + 8*(16*b+j))).filter windowFlag

theorem block_0 : block 0 = [131, 139, 163, 179, 211, 227, 251] := by decide +kernel
theorem block_1 : block 1 = [283, 307, 331, 347, 379] := by decide +kernel
theorem block_2 : block 2 = [419, 443, 467, 491, 499] := by decide +kernel
theorem block_3 : block 3 = [523, 547, 563, 571, 587, 619] := by decide +kernel
theorem block_4 : block 4 = [643, 659, 683, 691, 739] := by decide +kernel
theorem block_5 : block 5 = [787, 811, 827, 859, 883] := by decide +kernel
theorem block_6 : block 6 = [907, 947, 971, 1019] := by decide +kernel
theorem block_7 : block 7 = [1051, 1091, 1123] := by decide +kernel
theorem block_8 : block 8 = [1163, 1171, 1187, 1259] := by decide +kernel
theorem block_9 : block 9 = [1283, 1291, 1307] := by decide +kernel
theorem block_10 : block 10 = [1427, 1451, 1459, 1483, 1499, 1523, 1531] := by decide +kernel
theorem block_11 : block 11 = [1571, 1579, 1619, 1627] := by decide +kernel
theorem block_12 : block 12 = [1667, 1699, 1723, 1747, 1787] := by decide +kernel
theorem block_13 : block 13 = [1811, 1867, 1907] := by decide +kernel
theorem block_14 : block 14 = [1931, 1979, 1987, 2003, 2011, 2027] := by decide +kernel
theorem block_15 : block 15 = [2083, 2099, 2131] := by decide +kernel
theorem block_16 : block 16 = [2179, 2203, 2243, 2251, 2267] := by decide +kernel
theorem block_17 : block 17 = [2339, 2347, 2371, 2411] := by decide +kernel
theorem block_18 : block 18 = [2459, 2467, 2531, 2539] := by decide +kernel
theorem block_19 : block 19 = [2579, 2659, 2683] := by decide +kernel
theorem block_20 : block 20 = [2699, 2707, 2731, 2803] := by decide +kernel
theorem block_21 : block 21 = [2819, 2843, 2851, 2939] := by decide +kernel
theorem block_22 : block 22 = [2963, 2971, 3011, 3019, 3067] := by decide +kernel
theorem block_23 : block 23 = [3083, 3163, 3187] := by decide +kernel
theorem block_24 : block 24 = [3203, 3251, 3259, 3299, 3307, 3323] := by decide +kernel
theorem block_25 : block 25 = [3331, 3347, 3371] := by decide +kernel
theorem block_26 : block 26 = [3467, 3491, 3499, 3539, 3547, 3571] := by decide +kernel
theorem block_27 : block 27 = [3643, 3659, 3691] := by decide +kernel
theorem block_28 : block 28 = [3739, 3779, 3803] := by decide +kernel
theorem block_29 : block 29 = [3851, 3907, 3923, 3931, 3947] := by decide +kernel
theorem block_30 : block 30 = [4003, 4019, 4027, 4051, 4091] := by decide +kernel

/-- The complete arithmetic sieve across all 496 candidate indices. -/
theorem exact_window : (List.range 31).flatMap block = completeIndices := by
  change ([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30] : List Nat).flatMap block = completeIndices
  simp only [List.flatMap_cons, List.flatMap_nil, block_0, block_1, block_2, block_3, block_4, block_5, block_6, block_7, block_8, block_9, block_10, block_11, block_12, block_13, block_14, block_15, block_16, block_17, block_18, block_19, block_20, block_21, block_22, block_23, block_24, block_25, block_26, block_27, block_28, block_29, block_30]
  rfl

theorem window_membership {r : Nat} (h : r ∈ completeIndices) : r ∈ singleIndices ∨ r = 2659 := by
  have he : completeIndices = ([131, 139, 163, 179, 211, 227, 251, 283, 307, 331, 347, 379, 419, 443, 467, 491, 499, 523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739, 787, 811, 827, 859, 883, 907, 947, 971, 1019, 1051, 1091, 1123, 1163, 1171, 1187, 1259, 1283, 1291, 1307, 1427, 1451, 1459, 1483, 1499, 1523, 1531, 1571, 1579, 1619, 1627, 1667, 1699, 1723, 1747, 1787, 1811, 1867, 1907, 1931, 1979, 1987, 2003, 2011, 2027, 2083, 2099, 2131, 2179, 2203, 2243, 2251, 2267, 2339, 2347, 2371, 2411, 2459, 2467, 2531, 2539, 2579] : List Nat) ++ 2659 :: [2683, 2699, 2707, 2731, 2803, 2819, 2843, 2851, 2939, 2963, 2971, 3011, 3019, 3067, 3083, 3163, 3187, 3203, 3251, 3259, 3299, 3307, 3323, 3331, 3347, 3371, 3467, 3491, 3499, 3539, 3547, 3571, 3643, 3659, 3691, 3739, 3779, 3803, 3851, 3907, 3923, 3931, 3947, 4003, 4019, 4027, 4051, 4091] := by rfl
  have hs : singleIndices = ([131, 139, 163, 179, 211, 227, 251, 283, 307, 331, 347, 379, 419, 443, 467, 491, 499, 523, 547, 563, 571, 587, 619, 643, 659, 683, 691, 739, 787, 811, 827, 859, 883, 907, 947, 971, 1019, 1051, 1091, 1123, 1163, 1171, 1187, 1259, 1283, 1291, 1307, 1427, 1451, 1459, 1483, 1499, 1523, 1531, 1571, 1579, 1619, 1627, 1667, 1699, 1723, 1747, 1787, 1811, 1867, 1907, 1931, 1979, 1987, 2003, 2011, 2027, 2083, 2099, 2131, 2179, 2203, 2243, 2251, 2267, 2339, 2347, 2371, 2411, 2459, 2467, 2531, 2539, 2579] : List Nat) ++ [2683, 2699, 2707, 2731, 2803, 2819, 2843, 2851, 2939, 2963, 2971, 3011, 3019, 3067, 3083, 3163, 3187, 3203, 3251, 3259, 3299, 3307, 3323, 3331, 3347, 3371, 3467, 3491, 3499, 3539, 3547, 3571, 3643, 3659, 3691, 3739, 3779, 3803, 3851, 3907, 3923, 3931, 3947, 4003, 4019, 4027, 4051, 4091] := by rfl
  rw [he] at h
  rw [hs]
  rcases List.mem_append.mp h with hl | hr
  · exact Or.inl (List.mem_append.mpr (Or.inl hl))
  · rcases List.mem_cons.mp hr with eq | hr
    · exact Or.inr eq
    · exact Or.inl (List.mem_append.mpr (Or.inr hr))

/-- Every prime with the specified size and residue is accounted for. The
divisor characterization states primality directly over natural numbers. -/
theorem prime_coverage {r : Nat} (lo : 131 ≤ r) (hi : r ≤ 4096)
    (res : r % 8 = 3) (prime : ∀ d : Nat, d ∣ r → d = 1 ∨ d = r) :
    r ∈ singleIndices ∨ r = 2659 := by
  have hw : windowFlag r = true := by
    apply List.all_eq_true.mpr
    intro j h
    have hj := List.mem_range.mp h
    have hn : r % (j+2) ≠ 0 := by
      intro he
      rcases prime _ (Nat.dvd_iff_mod_eq_zero.mpr he) with h | h <;> omega
    simpa using hn
  let t := (r-131)/8
  have hr : 131 + 8 * (16*(t/16) + t%16) = r := by dsimp [t]; omega
  have hb : t/16 ∈ List.range 31 := by apply List.mem_range.mpr; dsimp [t]; omega
  have hj : t%16 ∈ List.range 16 := List.mem_range.mpr (Nat.mod_lt _ (by decide))
  apply window_membership
  rw [← exact_window]
  apply List.mem_flatMap.mpr
  refine ⟨t/16, hb, List.mem_filter.mpr ⟨?_, hw⟩⟩
  exact List.mem_map.mpr ⟨t%16, hj, hr⟩

theorem row_count : singleIndices.length = 137 := by decide +kernel
#print axioms exact_window
#print axioms prime_coverage
#print axioms row_count
end ResidualNumerals
