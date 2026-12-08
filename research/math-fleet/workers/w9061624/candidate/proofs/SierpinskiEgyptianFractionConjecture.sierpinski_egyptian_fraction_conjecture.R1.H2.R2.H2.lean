import OMAReductions.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2

/- The eleven polynomial denominator families come from the accepted sibling proof
   SierpinskiEgyptianFractionConjecture.sierpinski_egyptian_fraction_conjecture.R1.H2.R1.H2.R1.H2
   (Git blob f5c8f16842dcc4fb4ef2b8c47f960f4e64b2ff15). Each branch below checks
   positivity and the integer identity directly against this reduction's H2. -/

open SierpinskiEgyptianFractionConjecture
open OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1

theorem OMA.solution : OMA.R_SierpinskiEgyptianFractionConjecture_sierpinski_egyptian_fraction_conjecture_R1_H2_R2.H2 := by
  intro p hp h180 hlarge _ _ h7 h13 _ _ _ _ _ _ _ _
  have h1260 : p % 1260 = 1 := by omega
  let k := p / 1260
  let t := k / 13
  have hlt : k % 13 < 13 := Nat.mod_lt _ (by decide)
  have hform : p = 16380 * t + 1260 * (k % 13) + 1 := by dsimp [t, k]; omega
  interval_cases hr : k % 13
  · exact (h13 (by omega)).elim
  · have hd : 13 ∣ p := by omega
    have he := ((Nat.dvd_prime hp).mp hd).resolve_left (by decide : ¬ (13 : ℕ) = 1)
    omega
  · have hn : p = 16380 * t + 2521 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 507 + t * (3276)) (y := 98319 + t * (1274112 + t * (4127760)))
      (z := 1278147 + t * (16563456 + t * (53660880)))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 3781 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 776 + t * (3360)) (y := 1467028 + t * (12707520 + t * (27518400)))
      (z := 30248 + t * (131040))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 5041 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 45742034 + t * (297260964 + t * (482947920))) (y := 1014 + t * (3276))
      (z := 176943 + t * (1146600 + t * (1857492)))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 6301 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 389086750 + t * (2022926724 + t * (2629383120))) (y := 1274 + t * (3276))
      (z := 116375 + t * (601776 + t * (777924)))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 7561 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 388748815 + t * (1684352124 + t * (1824469920))) (y := 1547 + t * (3276))
      (z := 67235 + t * (288036 + t * (308448)))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 8821 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 1385020494 + t * (5143775364 + t * (4775818320))) (y := 1768 + t * (3276))
      (z := 821304 + t * (3046932 + t * (2825928)))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 10081 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 2024 + t * (3276)) (y := 523204 + t * (1696926 + t * (1375920)))
      (z := 10548839048 + t * (51353585052 + t * (83332594800 + t * (45075139200))))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 11341 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 4475918447 + t * (12929287644 + t * (9336993120))) (y := 2275 + t * (3276))
      (z := 758975 + t * (2189124 + t * (1578528)))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 12601 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 2522 + t * (3276)) (y := 3666891 + t * (9529758 + t * (6191640)))
      (z := 95339166 + t * (247773708 + t * (160982640)))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 13861 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 2651359802 + t * (6266395044 + t * (3702600720))) (y := 2782 + t * (3276))
      (z := 787199 + t * (1857240 + t * (1095444)))
    all_goals first | positivity | ring
  · have hn : p = 16380 * t + 15121 := by omega
    rw [hn]
    apply decomposition_of_identity
      (x := 868852660 + t * (1882386324 + t * (1019556720))) (y := 3042 + t * (3276))
      (z := 517140 + t * (1117116 + t * (603288)))
    all_goals first | positivity | ring
