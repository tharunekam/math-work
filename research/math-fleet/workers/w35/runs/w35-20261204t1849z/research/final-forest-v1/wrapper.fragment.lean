namespace OMA.W35

theorem w35_not_prime_of_proper_mod_factor {n r : ℕ}
    (h : 1 < r ∧ r < n ∧ n % r = 0) : ¬ Nat.Prime n := by
  intro hn
  rcases (Nat.dvd_prime hn).mp (Nat.dvd_of_mod_eq_zero h.2.2) with hr | hr
  · exact (ne_of_gt h.1) hr
  · exact (ne_of_lt h.2.1) hr

theorem w35_five_dvd_of_mod25 {n : ℕ} (h : n % 25 = 5) : 5 ∣ n := by
  omega

theorem w35_double_le_of_residue {d m : ℕ}
    (hmd : d < m) (hr : m % (2*d) = d) : 2*d ≤ m := by
  by_contra hn
  have hh : m < 2*d := by omega
  rw [Nat.mod_eq_of_lt hh] at hr
  omega

end OMA.W35

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R3_H1_R1_H2_R1.H1 := by
  refine ⟨15682, ?_⟩
  rintro n h hS he h4 hbig hsv h15 h25 h27 hns h3 h5 hx ⟨q, hq, hd⟩
  by_contra hsmall
  have hlarge : 15682 < padicValNat 2 n := by omega
  obtain ⟨hP, h5P, E⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hS
  rw [he] at E
  have hodd : ∀ q ∈ ([7321, 7561, 7817, 7841, 7873, 8513, 8761, 9433, 9473, 9497, 9833] : List ℕ), q % 2 = 1 := by decide +kernel
  have hmod := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.mod_of_dvd_two_mod_four hd (hodd q hq) h4
  have hD := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1.tpd hmod
  obtain ⟨c1, c2, c3, c4, f1, f2⟩ := OMA.W35.w35_leaf_numerical_certificates
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact OMA.W35.w35_common_forest_forbidden (d := 14642) (by norm_num)
      (OMA.W35.w35_double_le_of_residue (by omega) hmod) hP h5P E hD
      (OMA.W35.w35_five_dvd_of_mod25 f1)
      (OMA.W35.w35_not_prime_of_proper_mod_factor c1)
      (OMA.W35.w35_not_prime_of_proper_mod_factor c2)
  · exact w35_direct_7561_elim hx hd
  · exact w35_direct_7817_elim hx hd
  · exact OMA.W35.w35_common_forest_forbidden (d := 15682) (by norm_num)
      (OMA.W35.w35_double_le_of_residue hlarge hmod) hP h5P E hD
      (OMA.W35.w35_five_dvd_of_mod25 f2)
      (OMA.W35.w35_not_prime_of_proper_mod_factor c3)
      (OMA.W35.w35_not_prime_of_proper_mod_factor c4)
  · exact OMA.W35.w35_k_q7873 hP E hD
  · exact OMA.W35.w35_k_q8513 hP E hD
  · exact OMA.W35.w35_k_q8761 hP E hD
  · exact OMA.W35.w35_k_q9433 hP E hD
  · exact OMA.W35.w35_k_q9473 hP E hD
  · exact w35_direct_9497_elim hx hd
  · exact OMA.W35.w35_k_q9833 hP E hD
