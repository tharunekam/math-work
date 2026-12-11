import SeedSieveData53e6
import SeedSieveGcd53E6

namespace SeedSuccessorSieve53e6

set_option maxRecDepth 16000
set_option maxHeartbeats 2000000

private def blockers : List Nat :=
  ([3, 5, 53] ++ steps5000.map Prod.fst) ++ survivingPrimes.map (fun p => p*p)

private theorem passes_remainder {c d : Nat} (pass : passes c = true)
    (mem : d ∈ blockers) : (c % d != 0) = true := by
  simp only [passes, Bool.and_eq_true, List.all_eq_true] at pass
  simp only [blockers, List.mem_append, List.mem_map] at mem
  rcases mem with (h | h) | h
  · exact pass.1.1 d h
  · obtain ⟨e, he, rfl⟩ := h
    exact pass.1.2 e he
  · obtain ⟨p, hp, rfl⟩ := h
    exact pass.2 p hp

/-- Zero records membership in the gcd list. A positive hint indexes a divisor
    forbidden by the successor sieve, starting at index one. -/
private def checkHint (c : Nat) : Nat → Bool
  | 0 => SeedSieveGcd53E6.candidates.contains c
  | i+1 => match blockers[i]? with
    | none => false
    | some d => c % d == 0

private theorem hint_sound {c hint : Nat} (h : checkHint c hint = true)
    (pass : passes c = true) : c ∈ SeedSieveGcd53E6.candidates := by
  cases hint with
  | zero => simpa [checkHint] using h
  | succ i =>
    cases he : blockers[i]? with
    | none => simp [checkHint, he] at h
    | some d =>
      have hd : c % d = 0 := by simpa [checkHint, he] using h
      have hw := passes_remainder pass (List.mem_of_getElem? he)
      simp [hd] at hw

private def checkRow (start : Nat) : List Nat → Bool
  | [] => true
  | hint :: tail => checkHint (4*start+1) hint && checkRow (start+1) tail

private def Covers (lo hi : Nat) : Prop :=
  ∀ k, lo ≤ k → k < hi → passes (4*k+1) = true → 4*k+1 ∈ SeedSieveGcd53E6.candidates

private theorem row_sound {lo : Nat} {hints : List Nat}
    (h : checkRow lo hints = true) : Covers lo (lo + hints.length) := by
  induction hints generalizing lo with
  | nil =>
    intro k hlo hhi
    simp only [List.length_nil, Nat.add_zero] at hhi
    omega
  | cons hint tail ih =>
    simp only [checkRow, Bool.and_eq_true] at h
    intro k hlo hhi pass
    by_cases eqn : k = lo
    · subst k
      exact hint_sound h.1 pass
    · simp only [List.length_cons] at hhi
      exact ih h.2 k (by omega) (by omega) pass

private theorem join_rows {lo mid hi : Nat} (left : Covers lo mid) (right : Covers mid hi) :
    Covers lo hi := by
  intro k hlo hhi pass
  by_cases h : k < mid
  · exact left k hlo h pass
  · exact right k (by omega) hhi pass

private theorem row00 : Covers 0 25 :=
  row_sound (lo := 0) (hints := [0, 2, 1, 0, 5, 1, 2, 8, 1, 9, 10, 1, 638, 3, 1, 0, 2, 1, 16, 4, 1, 2, 19, 1, 20]) (by decide +kernel)

private theorem row01 : Covers 25 50 :=
  row_sound (lo := 25) (hints := [21, 1, 23, 24, 1, 4, 2, 1, 6, 26, 1, 2, 28, 1, 30, 7, 1, 639, 33, 1, 0, 2, 1, 36, 37]) (by decide +kernel)

private theorem row02 : Covers 50 75 :=
  row_sound (lo := 50) (hints := [1, 2, 4, 1, 0, 5, 1, 40, 41, 1, 43, 2, 1, 4, 45, 1, 2, 47, 1, 49, 50, 1, 5, 52, 1]) (by decide +kernel)

private theorem row03 : Covers 75 100 :=
  row_sound (lo := 75) (hints := [11, 2, 1, 55, 56, 1, 2, 12, 1, 58, 4, 1, 60, 61, 1, 6, 2, 1, 64, 8, 1, 2, 67, 1, 68]) (by decide +kernel)

private theorem row04 : Covers 100 125 :=
  row_sound (lo := 100) (hints := [69, 1, 70, 13, 1, 0, 2, 1, 0, 6, 1, 2, 75, 1, 76, 77, 1, 14, 4, 1, 9, 2, 1, 5, 15]) (by decide +kernel)

private theorem row05 : Covers 125 150 :=
  row_sound (lo := 125) (hints := [1, 2, 84, 1, 4, 85, 1, 7, 10, 1, 87, 2, 1, 17, 89, 1, 2, 91, 1, 93, 18, 1, 6, 95, 1]) (by decide +kernel)

private theorem row06 : Covers 150 175 :=
  row_sound (lo := 150) (hints := [97, 2, 1, 99, 100, 1, 2, 5, 1, 638, 103, 1, 4, 106, 1, 108, 2, 1, 109, 110, 1, 2, 3, 1, 5]) (by decide +kernel)

private theorem row07 : Covers 175 200 :=
  row_sound (lo := 175) (hints := [113, 1, 114, 7, 1, 0, 2, 1, 116, 4, 1, 2, 22, 1, 120, 121, 1, 122, 123, 1, 4, 2, 1, 0, 125]) (by decide +kernel)

private theorem row08 : Covers 200 225 :=
  row_sound (lo := 200) (hints := [1, 2, 126, 1, 6, 128, 1, 130, 5, 1, 8, 2, 1, 0, 132, 1, 2, 4, 1, 135, 136, 1, 0, 6, 1]) (by decide +kernel)

private theorem row09 : Covers 225 250 :=
  row_sound (lo := 225) (hints := [3, 2, 1, 4, 25, 1, 2, 142, 1, 143, 144, 1, 16, 146, 1, 640, 2, 1, 27, 149, 1, 2, 7, 1, 151]) (by decide +kernel)

private theorem row10 : Covers 250 275 :=
  row_sound (lo := 250) (hints := [4, 1, 152, 153, 1, 155, 2, 1, 157, 5, 1, 2, 159, 1, 29, 161, 1, 163, 8, 1, 7, 2, 1, 166, 167]) (by decide +kernel)

private theorem row11 : Covers 275 300 :=
  row_sound (lo := 275) (hints := [1, 2, 169, 1, 170, 6, 1, 172, 4, 1, 31, 2, 1, 174, 19, 1, 2, 32, 1, 4, 177, 1, 8, 179, 1]) (by decide +kernel)

private theorem row12 : Covers 300 325 :=
  row_sound (lo := 300) (hints := [180, 2, 1, 181, 182, 1, 2, 184, 1, 186, 5, 1, 187, 34, 1, 20, 2, 1, 6, 189, 1, 2, 192, 1, 194]) (by decide +kernel)

private theorem row13 : Covers 325 350 :=
  row_sound (lo := 325) (hints := [195, 1, 4, 21, 1, 199, 2, 1, 11, 35, 1, 2, 6, 1, 7, 201, 1, 9, 203, 1, 204, 2, 1, 38, 4]) (by decide +kernel)

private theorem row14 : Covers 350 375 :=
  row_sound (lo := 350) (hints := [1, 2, 206, 1, 23, 8, 1, 209, 210, 1, 4, 2, 1, 0, 12, 1, 2, 24, 1, 0, 215, 1, 217, 218, 1]) (by decide +kernel)

private theorem row15 : Covers 375 400 :=
  row_sound (lo := 375) (hints := [6, 2, 1, 5, 9, 1, 2, 4, 1, 3, 7, 1, 224, 225, 1, 0, 2, 1, 4, 6, 1, 2, 39, 1, 231]) (by decide +kernel)

private theorem row16 : Covers 400 425 :=
  row_sound (lo := 400) (hints := [232, 1, 234, 235, 1, 237, 2, 1, 7, 239, 1, 2, 5, 1, 240, 4, 1, 242, 42, 1, 10, 2, 1, 243, 244]) (by decide +kernel)

private theorem row17 : Covers 425 450 :=
  row_sound (lo := 425) (hints := [1, 2, 246, 1, 5, 247, 1, 6, 249, 1, 250, 2, 1, 252, 44, 1, 2, 8, 1, 0, 26, 1, 255, 4, 1]) (by decide +kernel)

private theorem row18 : Covers 450 475 :=
  row_sound (lo := 450) (hints := [256, 2, 1, 9, 7, 1, 2, 13, 1, 4, 46, 1, 11, 5, 1, 261, 2, 1, 264, 265, 1, 2, 267, 1, 48]) (by decide +kernel)

private theorem row19 : Covers 475 500 :=
  row_sound (lo := 475) (hints := [268, 1, 7, 270, 1, 5, 2, 1, 272, 28, 1, 2, 273, 1, 6, 3, 1, 4, 274, 1, 51, 2, 1, 277, 278]) (by decide +kernel)

private theorem row20 : Covers 500 525 :=
  row_sound (lo := 500) (hints := [1, 2, 10, 1, 282, 11, 1, 284, 6, 1, 30, 2, 1, 286, 4, 1, 2, 288, 1, 14, 289, 1, 292, 7, 1]) (by decide +kernel)

private theorem row21 : Covers 525 550 :=
  row_sound (lo := 525) (hints := [4, 2, 1, 295, 8, 1, 2, 296, 1, 298, 299, 1, 53, 301, 1, 302, 2, 1, 3, 54, 1, 2, 4, 1, 639]) (by decide +kernel)

private theorem row22 : Covers 550 575 :=
  row_sound (lo := 550) (hints := [15, 1, 12, 306, 1, 307, 2, 1, 4, 308, 1, 2, 33, 1, 9, 5, 1, 313, 314, 1, 315, 2, 1, 317, 318]) (by decide +kernel)

private theorem row23 : Covers 575 600 :=
  row_sound (lo := 575) (hints := [1, 2, 319, 1, 57, 4, 1, 5, 321, 1, 323, 2, 1, 0, 326, 1, 2, 7, 1, 328, 329, 1, 331, 332, 1]) (by decide +kernel)

private theorem row24 : Covers 600 625 :=
  row_sound (lo := 600) (hints := [638, 2, 1, 6, 335, 1, 2, 59, 1, 337, 338, 1, 17, 4, 1, 7, 2, 1, 342, 343, 1, 2, 6, 1, 4]) (by decide +kernel)

private theorem row25 : Covers 625 650 :=
  row_sound (lo := 625) (hints := [10, 1, 36, 62, 1, 345, 2, 1, 5, 11, 1, 2, 349, 1, 351, 37, 1, 63, 18, 1, 8, 2, 1, 354, 3]) (by decide +kernel)

private theorem row26 : Covers 650 675 :=
  row_sound (lo := 650) (hints := [1, 2, 355, 1, 356, 357, 1, 4, 358, 1, 6, 2, 1, 65, 360, 1, 2, 5, 1, 0, 66, 1, 366, 367, 1]) (by decide +kernel)

private theorem row27 : Covers 675 700 :=
  row_sound (lo := 675) (hints := [9, 2, 1, 371, 4, 1, 2, 373, 1, 5, 375, 1, 376, 377, 1, 4, 2, 1, 12, 379, 1, 2, 380, 1, 382]) (by decide +kernel)

private theorem row28 : Covers 700 725 :=
  row_sound (lo := 700) (hints := [383, 1, 3, 8, 1, 0, 2, 1, 386, 387, 1, 2, 4, 1, 390, 391, 1, 6, 5, 1, 11, 2, 1, 4, 394]) (by decide +kernel)

private theorem row29 : Covers 725 750 :=
  row_sound (lo := 725) (hints := [1, 2, 396, 1, 397, 7, 1, 8, 71, 1, 5, 2, 1, 0, 400, 1, 2, 402, 1, 40, 4, 1, 638, 10, 1]) (by decide +kernel)

private theorem row30 : Covers 750 775 :=
  row_sound (lo := 750) (hints := [405, 2, 1, 7, 72, 1, 2, 41, 1, 409, 410, 1, 411, 11, 1, 412, 2, 1, 73, 5, 1, 2, 416, 1, 6]) (by decide +kernel)

private theorem row31 : Covers 775 800 :=
  row_sound (lo := 775) (hints := [74, 1, 417, 4, 1, 0, 2, 1, 43, 419, 1, 2, 12, 1, 4, 8, 1, 422, 6, 1, 423, 2, 1, 0, 7]) (by decide +kernel)

private theorem row32 : Covers 800 825 :=
  row_sound (lo := 800) (hints := [1, 2, 427, 1, 428, 429, 1, 430, 3, 1, 78, 2, 1, 432, 433, 1, 2, 79, 1, 8, 5, 1, 4, 9, 1]) (by decide +kernel)

private theorem row33 : Covers 825 850 :=
  row_sound (lo := 825) (hints := [0, 2, 1, 438, 22, 1, 2, 441, 1, 12, 45, 1, 5, 80, 1, 446, 2, 1, 448, 4, 1, 2, 449, 1, 11]) (by decide +kernel)

private theorem row34 : Covers 850 875 :=
  row_sound (lo := 850) (hints := [6, 1, 0, 451, 1, 4, 2, 1, 452, 81, 1, 2, 453, 1, 454, 455, 1, 457, 7, 1, 13, 2, 1, 82, 47]) (by decide +kernel)

private theorem row35 : Covers 875 900 :=
  row_sound (lo := 875) (hints := [1, 2, 4, 1, 461, 83, 1, 463, 464, 1, 466, 2, 1, 4, 468, 1, 2, 11, 1, 16, 471, 1, 9, 472, 1]) (by decide +kernel)

private theorem row36 : Covers 900 925 :=
  row_sound (lo := 900) (hints := [49, 2, 1, 474, 475, 1, 2, 6, 1, 478, 4, 1, 10, 50, 1, 86, 2, 1, 482, 483, 1, 2, 5, 1, 485]) (by decide +kernel)

private theorem row37 : Covers 925 950 :=
  row_sound (lo := 925) (hints := [486, 1, 487, 12, 1, 641, 2, 1, 490, 9, 1, 2, 7, 1, 5, 492, 1, 494, 4, 1, 6, 2, 1, 496, 497]) (by decide +kernel)

private theorem row38 : Covers 950 975 :=
  row_sound (lo := 950) (hints := [1, 2, 52, 1, 4, 499, 1, 88, 501, 1, 7, 2, 1, 504, 6, 1, 2, 3, 1, 506, 507, 1, 508, 5, 1]) (by decide +kernel)

private theorem row39 : Covers 975 1000 :=
  row_sound (lo := 975) (hints := [12, 2, 1, 11, 511, 1, 2, 514, 1, 0, 90, 1, 4, 13, 1, 5, 2, 1, 8, 10, 1, 2, 518, 1, 92]) (by decide +kernel)

private theorem row40 : Covers 1000 1025 :=
  row_sound (lo := 1000) (hints := [519, 1, 6, 522, 1, 524, 2, 1, 9, 4, 1, 2, 526, 1, 528, 25, 1, 55, 529, 1, 3, 2, 1, 532, 5]) (by decide +kernel)

private theorem row41 : Covers 1025 1050 :=
  row_sound (lo := 1025) (hints := [1, 2, 94, 1, 7, 56, 1, 536, 537, 1, 10, 2, 1, 539, 540, 1, 2, 4, 1, 542, 9, 1, 13, 96, 1]) (by decide +kernel)

private theorem row42 : Covers 1050 1075 :=
  row_sound (lo := 1050) (hints := [543, 2, 1, 4, 545, 1, 2, 547, 1, 6, 549, 1, 98, 551, 1, 553, 2, 1, 555, 12, 1, 2, 557, 1, 558]) (by decide +kernel)

private theorem row43 : Covers 1075 1100 :=
  row_sound (lo := 1075) (hints := [4, 1, 27, 6, 1, 8, 2, 1, 101, 560, 1, 2, 562, 1, 563, 19, 1, 5, 565, 1, 58, 2, 1, 7, 567]) (by decide +kernel)

private theorem row44 : Covers 1100 1125 :=
  row_sound (lo := 1100) (hints := [1, 2, 568, 1, 102, 569, 1, 11, 4, 1, 571, 2, 1, 16, 574, 1, 2, 10, 1, 4, 576, 1, 14, 578, 1]) (by decide +kernel)

private theorem row45 : Covers 1125 1150 :=
  row_sound (lo := 1125) (hints := [104, 2, 1, 580, 581, 1, 2, 105, 1, 60, 6, 1, 585, 8, 1, 586, 2, 1, 5, 7, 1, 2, 61, 1, 590]) (by decide +kernel)

private theorem row46 : Covers 1150 1175 :=
  row_sound (lo := 1150) (hints := [11, 1, 4, 107, 1, 592, 2, 1, 10, 593, 1, 2, 596, 1, 598, 13, 1, 7, 600, 1, 29, 2, 1, 6, 4]) (by decide +kernel)

private theorem row47 : Covers 1175 1200 :=
  row_sound (lo := 1175) (hints := [1, 2, 5, 1, 3, 604, 1, 606, 607, 1, 4, 2, 1, 20, 14, 1, 2, 6, 1, 5, 111, 1, 612, 613, 1]) (by decide +kernel)

private theorem row48 : Covers 1200 1225 :=
  row_sound (lo := 1200) (hints := [615, 2, 1, 616, 617, 1, 2, 4, 1, 112, 12, 1, 64, 7, 1, 619, 2, 1, 4, 621, 1, 2, 622, 1, 13]) (by decide +kernel)

private theorem row49 : Covers 1225 1250 :=
  row_sound (lo := 1225) (hints := [8, 1, 624, 5, 1, 6, 2, 1, 627, 628, 1, 2, 21, 1, 631, 4, 1, 633, 634, 1, 5, 2, 1, 636, 6]) (by decide +kernel)

private theorem coverage : Covers 0 1250 :=
  join_rows row00 <| join_rows row01 <| join_rows row02 <| join_rows row03 <| join_rows row04 <|
  join_rows row05 <| join_rows row06 <| join_rows row07 <| join_rows row08 <| join_rows row09 <|
  join_rows row10 <| join_rows row11 <| join_rows row12 <| join_rows row13 <| join_rows row14 <|
  join_rows row15 <| join_rows row16 <| join_rows row17 <| join_rows row18 <| join_rows row19 <|
  join_rows row20 <| join_rows row21 <| join_rows row22 <| join_rows row23 <| join_rows row24 <|
  join_rows row25 <| join_rows row26 <| join_rows row27 <| join_rows row28 <| join_rows row29 <|
  join_rows row30 <| join_rows row31 <| join_rows row32 <| join_rows row33 <| join_rows row34 <|
  join_rows row35 <| join_rows row36 <| join_rows row37 <| join_rows row38 <| join_rows row39 <|
  join_rows row40 <| join_rows row41 <| join_rows row42 <| join_rows row43 <| join_rows row44 <|
  join_rows row45 <| join_rows row46 <| join_rows row47 <| join_rows row48 <| row49

/-- All cofactor candidates through 5000 that pass the sieve and are 1 modulo 4 occur in the gcd table. -/
theorem mod_four_candidates {c : Nat} (hi : c ≤ 5000) (residue : c % 4 = 1)
    (pass : passes c = true) : c ∈ SeedSieveGcd53E6.candidates := by
  have eqn : 4 * (c / 4) + 1 = c := by omega
  have h := coverage (c / 4) (Nat.zero_le _) (by omega)
  simpa only [eqn] using h (by simpa only [eqn] using pass)

theorem minimum_from_1029 {c : Nat} (lo : 1029 ≤ c) (residue : c % 4 = 1)
    (pass : passes c = true) : 1453 ≤ c := by
  by_cases hi : c ≤ 5000
  · have h := mod_four_candidates hi residue pass
    simp only [SeedSieveGcd53E6.candidates, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · omega

theorem minimum_from_2509 {c : Nat} (lo : 2509 ≤ c) (residue : c % 4 = 1)
    (pass : passes c = true) : 2677 ≤ c := by
  by_cases hi : c ≤ 5000
  · have h := mod_four_candidates hi residue pass
    simp only [SeedSieveGcd53E6.candidates, List.mem_cons, List.not_mem_nil, or_false] at h
    omega
  · omega

theorem first_relaxed_minimum_passes : passes 1453 = true := by decide +kernel

theorem second_relaxed_minimum_passes : passes 2677 = true := by decide +kernel

/-- A divisor with the listed level-18 seed conditions has residual cofactor at least 5001. -/
theorem cofactor_gt_5000 {q c s : Nat} (large : 1 < q) (divisor : q ∣ 53^786432 + 1)
    (res : q % 524288 = 1) (form : q + 1 = 2 * c * 53^s) (pass : passes c = true) :
    5000 < c := by
  by_cases hi : c ≤ 5000
  · exact False.elim (SeedSieveGcd53E6.no_survivor large divisor form
      (mod_four_candidates hi (ResidualCofactor.mod_four res form) pass))
  · omega


/-- The first two integers above 5000 that are 1 modulo four have a factor
    of 3 or 5. Removing them also bounds q relative to the power of 53. -/
theorem divisor_scale_bound {q c s : Nat} (large : 1 < q) (divisor : q ∣ 53^786432 + 1)
    (res : q % 524288 = 1) (form : q + 1 = 2 * c * 53^s) (pass : passes c = true) :
    10017 * 53^s ≤ q := by
  have hbound := cofactor_gt_5000 large divisor res form pass
  have hmod := ResidualCofactor.mod_four res form
  have h3 : c % 3 ≠ 0 := by
    simpa using passes_remainder pass (d := 3) (by simp [blockers])
  have h5 : c % 5 ≠ 0 := by
    simpa using passes_remainder pass (d := 5) (by simp [blockers])
  have n1 : c ≠ 5001 := by
    intro eqn
    exact h3 (by rw [eqn])
  have n5 : c ≠ 5005 := by
    intro eqn
    exact h5 (by rw [eqn])
  have hc : 5009 ≤ c := by omega
  have h := Nat.mul_le_mul_right (53^s) (show 10017 + 1 ≤ 2*c by omega)
  rw [Nat.add_mul, Nat.one_mul, ← form] at h
  have pos := Nat.one_le_pow s 53 (by decide)
  exact Nat.le_of_succ_le_succ (Nat.le_trans (Nat.add_le_add_left pos _) h)

end SeedSuccessorSieve53e6
