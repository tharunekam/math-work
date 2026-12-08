import OMAStatements.S_oeis_a330073

/-! Exact first descent for the 143 classes of the registered A330073 reduction.
The classification of residues belongs to @EtienneLefranc. The original
affine-descent argument for a sibling is due to @manolosake. Here each
transition is precisely one application of the map, including the intermediate
multiple of five. Each stored pair gives the residue and terminal intercept. -/

open OMA.S_oeis_a330073

namespace A330073.FirstDescent

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

def seven : List (ℕ × ℕ) :=
  [(71, 25), (106, 37), (126, 44), (146, 51), (161, 56), (181, 63), (201, 70), (236, 82), (401, 139), (421, 146), (436, 151), (456, 158), (476, 165), (496, 172), (511, 177), (531, 184), (696, 241), (731, 253), (751, 260), (771, 267), (786, 272), (806, 279), (826, 286), (861, 298), (1026, 355), (1046, 362), (1061, 367), (1081, 374), (1101, 381), (1121, 388), (1136, 393), (1156, 400), (1321, 457), (1356, 469), (1376, 476), (1396, 483), (1411, 488), (1431, 495), (1451, 502), (1486, 514), (1651, 571), (1671, 578), (1686, 583), (1706, 590), (1726, 597), (1746, 604), (1761, 609), (1781, 616), (1946, 673), (1981, 685), (2001, 692), (2021, 699), (2036, 704), (2056, 711), (2076, 718), (2111, 730), (2276, 787), (2296, 794), (2311, 799), (2331, 806), (2351, 813), (2371, 820), (2386, 825), (2406, 832), (2571, 889), (2606, 901), (2626, 908), (2646, 915), (2661, 920), (2681, 927), (2701, 934), (2736, 946), (2901, 1003), (2921, 1010), (2936, 1015), (2956, 1022), (2976, 1029), (2996, 1036), (3011, 1041), (3031, 1048)]

def nine : List (ℕ × ℕ) :=
  [(121, 51), (136, 57), (196, 82), (206, 86), (276, 115), (326, 136), (396, 165), (406, 169), (411, 171), (481, 200), (601, 250), (611, 254), (671, 279), (681, 283), (686, 285), (871, 362), (876, 364), (886, 368), (946, 393), (956, 397), (1076, 447), (1146, 476), (1151, 478), (1161, 482), (1231, 511), (1281, 532), (1351, 561), (1361, 565), (1421, 590), (1436, 596), (1556, 646), (1621, 673), (1626, 675), (1636, 679), (1696, 704), (1826, 758), (1831, 760), (1896, 787), (1901, 789), (1911, 793), (2031, 843), (2101, 872), (2106, 874), (2171, 901), (2186, 907), (2236, 928), (2306, 957), (2376, 986), (2446, 1015), (2496, 1036), (2511, 1042), (2576, 1069), (2581, 1071), (2651, 1100), (2771, 1150), (2781, 1154), (2786, 1156), (2851, 1183), (2856, 1185), (2986, 1239), (3046, 1264), (3056, 1268), (3061, 1270)]

private def cert (r u v : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, b => decide (a = u ∧ b = v ∧ a ≤ 3125 ∧ b < r)
  | k + 1, a, b =>
    if 3125 ≤ a ∧ r ≤ b ∧ a % 5 = 0 then
      if b % 5 = 0 then cert r u v k (a / 5) (b / 5)
      else cert r u v k (5 * (a / 5 + a)) (5 * (b / 5 + b + 1))
    else false

def FirstAt (start lower finish k : ℕ) : Prop :=
  (f^[k]) start = finish ∧ finish < lower ∧
    ∀ j : ℕ, j < k → lower ≤ (f^[j]) start

private theorem prependStep {x y lower z k : ℕ} (step : f x = y)
    (above : lower ≤ x) (h : FirstAt y lower z k) : FirstAt x lower z (k+1) := by
  obtain ⟨hend, hlt, hbefore⟩ := h
  refine ⟨?_, hlt, ?_⟩
  · rw [Function.iterate_succ_apply, step]
    exact hend
  · intro j hj
    cases j with
    | zero => exact above
    | succ j =>
      rw [Function.iterate_succ_apply, step]
      exact hbefore j (by omega)

private theorem sound (r u v q k a b : ℕ) (h : cert r u v k a b = true) :
    FirstAt (a*q+b) (3125*q+r) (u*q+v) k := by
  induction k generalizing a b with
  | zero =>
    obtain ⟨rfl, rfl, ha, hb⟩ := of_decide_eq_true h
    exact ⟨rfl, Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_right q ha) hb,
      fun _ hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ k ih =>
    rw [cert] at h
    split at h
    · rename_i hr
      obtain ⟨hlo, hbo, ha⟩ := hr
      have above := Nat.add_le_add (Nat.mul_le_mul_right q hlo) hbo
      have ha' : a*q = 5*((a/5)*q) := by
        rw [← Nat.mul_assoc, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero ha)]
      have hm : (a*q+b)%5 = b%5 := by rw [ha']; omega
      have hd : (a*q+b)/5 = a/5*q+b/5 := by rw [ha']; omega
      split at h
      · rename_i hb
        refine prependStep ?_ above (ih _ _ h)
        simp only [f, hm, hb, if_true, hd]
      · rename_i hb
        refine prependStep ?_ above (ih _ _ h)
        simp only [f, hm, hb, if_false, hd]
        ring
    · contradiction

theorem seven_exact {r b : ℕ} (h : (r,b) ∈ seven) (q : ℕ) :
    FirstAt (3125*q+r) (3125*q+r) (1080*q+b) 7 := by
  have hc : seven.all (fun p => cert p.1 1080 p.2 7 3125 p.1) = true := by
    decide +kernel
  exact sound r 1080 b q 7 3125 r (List.all_eq_true.mp hc _ h)

theorem nine_exact {r b : ℕ} (h : (r,b) ∈ nine) (q : ℕ) :
    FirstAt (3125*q+r) (3125*q+r) (1296*q+b) 9 := by
  have hc : nine.all (fun p => cert p.1 1296 p.2 9 3125 p.1) = true := by
    decide +kernel
  exact sound r 1296 b q 9 3125 r (List.all_eq_true.mp hc _ h)

theorem class_counts : seven.length = 80 ∧ nine.length = 63 ∧
    ((seven ++ nine).map Prod.fst).Nodup := by decide +kernel

/-- The exact list in the registered antecedent, in canonical order. -/
def registered : List ℕ :=
  [71, 106, 121, 126, 136, 146, 161, 181, 196, 201, 206, 236, 276, 326, 396, 401, 406, 411, 421, 436, 456, 476, 481, 496, 511, 531, 601, 611, 671, 681, 686, 696, 731, 751, 771, 786, 806, 826, 861, 871, 876, 886, 946, 956, 1026, 1046, 1061, 1076, 1081, 1101, 1121, 1136, 1146, 1151, 1156, 1161, 1231, 1281, 1321, 1351, 1356, 1361, 1376, 1396, 1411, 1421, 1431, 1436, 1451, 1486, 1556, 1621, 1626, 1636, 1651, 1671, 1686, 1696, 1706, 1726, 1746, 1761, 1781, 1826, 1831, 1896, 1901, 1911, 1946, 1981, 2001, 2021, 2031, 2036, 2056, 2076, 2101, 2106, 2111, 2171, 2186, 2236, 2276, 2296, 2306, 2311, 2331, 2351, 2371, 2376, 2386, 2406, 2446, 2496, 2511, 2571, 2576, 2581, 2606, 2626, 2646, 2651, 2661, 2681, 2701, 2736, 2771, 2781, 2786, 2851, 2856, 2901, 2921, 2936, 2956, 2976, 2986, 2996, 3011, 3031, 3046, 3056, 3061]

theorem covered {r : ℕ} (hr : r ∈ registered) :
    r ∈ (seven.map Prod.fst ++ nine.map Prod.fst) := by
  have hc : registered.all (fun d => decide
      (d ∈ (seven.map Prod.fst ++ nine.map Prod.fst))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc _ hr)

theorem first_descent {r : ℕ} (hr : r ∈ registered) (q : ℕ) :
    (∃ b, FirstAt (3125*q+r) (3125*q+r) (1080*q+b) 7) ∨
    (∃ b, FirstAt (3125*q+r) (3125*q+r) (1296*q+b) 9) := by
  rcases List.mem_append.mp (covered hr) with h | h
  · obtain ⟨⟨a,b⟩, hab, hval⟩ := List.mem_map.mp h
    change a = r at hval
    subst r
    exact Or.inl ⟨b, seven_exact hab q⟩
  · obtain ⟨⟨a,b⟩, hab, hval⟩ := List.mem_map.mp h
    change a = r at hval
    subst r
    exact Or.inr ⟨b, nine_exact hab q⟩

/-- The intercept inequality is sharp at just one tabulated residue. -/
private theorem intercept {r b : ℕ} (h : (r,b) ∈ seven ++ nine) :
    121*b ≤ 51*r ∧ (121*b = 51*r ↔ r = 121) := by
  have hc : (seven ++ nine).all (fun p => decide
      (121*p.2 ≤ 51*p.1 ∧ (121*p.2 = 51*p.1 ↔ p.1 = 121))) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc _ h)

private theorem ratio {r b a : ℕ} (q : ℕ) (ha : a = 1080 ∨ a = 1296)
    (h : (r,b) ∈ seven ++ nine) :
    121*(a*q+b) ≤ 51*(3125*q+r) ∧
    (121*(a*q+b) = 51*(3125*q+r) ↔ q = 0 ∧ r = 121) := by
  obtain ⟨hle, heq⟩ := intercept h
  rcases ha with rfl | rfl <;> constructor
  all_goals omega

/-- The sharp uniform contraction factor at first descent is 51/121.
Equality occurs exactly at the single input 121. -/
theorem sharp_contraction {r : ℕ} (hr : r ∈ registered) (q : ℕ) :
    ∃ k : ℕ, (k = 7 ∨ k = 9) ∧
      (∀ j : ℕ, j < k → 3125*q+r ≤ (f^[j]) (3125*q+r)) ∧
      (f^[k]) (3125*q+r) < 3125*q+r ∧
      121*((f^[k]) (3125*q+r)) ≤ 51*(3125*q+r) ∧
      (121*((f^[k]) (3125*q+r)) = 51*(3125*q+r) ↔ q = 0 ∧ r = 121) := by
  rcases List.mem_append.mp (covered hr) with h | h
  · obtain ⟨⟨a,b⟩, hab, hval⟩ := List.mem_map.mp h
    change a = r at hval
    subst r
    obtain ⟨hend, hfall, hbefore⟩ := seven_exact hab q
    refine ⟨7, Or.inl rfl, hbefore, ?_⟩
    rw [hend]
    exact ⟨hfall, ratio q (Or.inl rfl) (List.mem_append.mpr (Or.inl hab))⟩
  · obtain ⟨⟨a,b⟩, hab, hval⟩ := List.mem_map.mp h
    change a = r at hval
    subst r
    obtain ⟨hend, hfall, hbefore⟩ := nine_exact hab q
    refine ⟨9, Or.inr rfl, hbefore, ?_⟩
    rw [hend]
    exact ⟨hfall, ratio q (Or.inr rfl) (List.mem_append.mpr (Or.inr hab))⟩

theorem equality_witness : FirstAt 121 121 51 9 := by
  have h : (121,51) ∈ nine := by decide +kernel
  simpa using nine_exact h 0

end A330073.FirstDescent

