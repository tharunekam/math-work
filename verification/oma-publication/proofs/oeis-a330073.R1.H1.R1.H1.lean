import OMAReductions.R_oeis_a330073_R1_H1_R1

/-! Uniform descent for the 143 listed classes modulo 3125.
The residue list is due to @EtienneLefranc. The affine checker and its soundness
proof are adapted from @manolosake's proof of the disjoint sibling in PR #220391. -/

open OMA.S_oeis_a330073

private def falls (r : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a ≤ 3125 ∧ b < r)
  | t + 1, a, b =>
    if a ≤ 3125 ∧ b < r then true else
    if a % 5 = 0 then
      if b % 5 = 0 then falls r t (a / 5) (b / 5)
      else falls r t (a / 5 + a) (b / 5 + b + 1)
    else false

private theorem descent (r q t a b : ℕ) (h : falls r t a b = true) :
    ∃ k : ℕ, (f^[k]) (a * q + b) < 3125 * q + r := by
  have done (c d : ℕ) (hd : c ≤ 3125 ∧ d < r) :
      ∃ k : ℕ, (f^[k]) (c * q + d) < 3125 * q + r :=
    ⟨0, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q hd.1) hd.2⟩
  induction t generalizing a b with
  | zero => exact done a b (of_decide_eq_true h)
  | succ t ih =>
    rw [falls] at h
    split at h
    · exact done a b (by assumption)
    split at h
    · rename_i ha
      have ha' : a * q = 5 * ((a / 5) * q) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)]
      have hm : (a * q + b) % 5 = b % 5 := by rw [ha']; omega
      have hd : (a * q + b) / 5 = a / 5 * q + b / 5 := by rw [ha']; omega
      split at h
      · rename_i hb
        obtain ⟨k,hk⟩ := ih _ _ h
        refine ⟨k+1, ?_⟩
        rw [Function.iterate_succ_apply, show f (a*q+b) = a/5*q+b/5 by
          simp only [f, hm, hb, if_true, hd]]
        exact hk
      · rename_i hb
        obtain ⟨k,hk⟩ := ih _ _ h
        have jump : f (f (a*q+b)) = (a/5+a)*q + (b/5+b+1) := by
          simp only [f, hm, hb, if_false, hd, Nat.mul_mod_right, if_true,
            Nat.mul_div_cancel_left _ (by decide : 0 < 5)]
          ring
        refine ⟨k+1+1, ?_⟩
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply, jump]
        exact hk
    · contradiction

theorem OMA.solution : OMA.R_oeis_a330073_R1_H1_R1.H1 := by
  intro y _ _ hy
  have check : ([71, 106, 121, 126, 136, 146, 161, 181, 196, 201, 206, 236, 276, 326, 396, 401, 406, 411, 421, 436, 456, 476, 481, 496, 511, 531, 601, 611, 671, 681, 686, 696, 731, 751, 771, 786, 806, 826, 861, 871, 876, 886, 946, 956, 1026, 1046, 1061, 1076, 1081, 1101, 1121, 1136, 1146, 1151, 1156, 1161, 1231, 1281, 1321, 1351, 1356, 1361, 1376, 1396, 1411, 1421, 1431, 1436, 1451, 1486, 1556, 1621, 1626, 1636, 1651, 1671, 1686, 1696, 1706, 1726, 1746, 1761, 1781, 1826, 1831, 1896, 1901, 1911, 1946, 1981, 2001, 2021, 2031, 2036, 2056, 2076, 2101, 2106, 2111, 2171, 2186, 2236, 2276, 2296, 2306, 2311, 2331, 2351, 2371, 2376, 2386, 2406, 2446, 2496, 2511, 2571, 2576, 2581, 2606, 2626, 2646, 2651, 2661, 2681, 2701, 2736, 2771, 2781, 2786, 2851, 2856, 2901, 2921, 2936, 2956, 2976, 2986, 2996, 3011, 3031, 3046, 3056, 3061] : List ℕ).all (fun r => falls r 5 3125 r) = true := by
    decide +kernel
  have h := List.all_eq_true.mp check _ hy
  obtain ⟨k, hk⟩ := descent (y % 3125) (y / 3125) 5 3125 _ h
  rw [Nat.div_add_mod] at hk
  exact ⟨k,hk⟩
