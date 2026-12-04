import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-! Attribution: Mason Hargrave, Zenodo v6 DOI 10.5281/zenodo.24734755, CC BY 4.0. Only the original Closed/rho/gap interface used here. This probe compiles the arithmetic under an explicit gap hypothesis; it is not a proof of the gap or target. -/
namespace OMA.W35.HargraveGap

open Finset

/-- `Q` is a set of odd primes and the odd part of `∏ (p+1)` divides `∏ p`. -/
def Closed (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p.Prime ∧ p ≠ 2) ∧ ∃ B : ℕ, (∏ p ∈ Q, (p + 1)) ∣ 2 ^ B * ∏ p ∈ Q, p

/-- `σ*(m)/m` for `m = ∏_{p ∈ Q} p`. -/
def rho (Q : Finset ℕ) : ℚ := ∏ p ∈ Q, (1 + 1 / (p : ℚ))

/-- Theorem A. -/
def TheoremA : Prop :=
  ∀ Q : Finset ℕ, Closed Q →
    rho Q ≠ 2 ∧
    (rho Q < 2 → 2 - rho Q > 1 / 17645000000) ∧
    (rho Q > 2 → rho Q - 2 ≥
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967)

end OMA.W35.HargraveGap

namespace OMA.W35

open Finset HargraveGap

theorem w35_augmented_closed {T : Finset ℕ} {b : ℕ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (h3 : 3 ∉ T) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p) :
    HargraveGap.Closed (insert 3 (insert 5 T)) := by
  classical
  have h35 : 3 ∉ insert 5 T := by simp [h3]
  refine ⟨?_, b + 3, ?_⟩
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · norm_num
    rcases Finset.mem_insert.mp hp with rfl | hp
    · norm_num
    exact hT p hp
  simp only [Finset.prod_insert h35, Finset.prod_insert h5]
  rcases hdiv with ⟨k, hk⟩
  refine ⟨k, ?_⟩
  calc
    2 ^ (b + 3) * (3 * (5 * ∏ p ∈ T, p)) =
        24 * (2 ^ b * 5 * ∏ p ∈ T, p) := by rw [pow_add]; ring
    _ = 24 * ((∏ p ∈ T, (p + 1)) * k) := by rw [hk]
    _ = ((3 + 1) * ((5 + 1) * ∏ p ∈ T, (p + 1))) * k := by ring

theorem w35_augmented_rho {T : Finset ℕ} (h3 : 3 ∉ T) (h5 : 5 ∉ T) :
    HargraveGap.rho (insert 3 (insert 5 T)) = (8 / 5) * HargraveGap.rho T := by
  classical
  have h35 : 3 ∉ insert 5 T := by simp [h3]
  unfold HargraveGap.rho
  rw [Finset.prod_insert h35, Finset.prod_insert h5]
  push_cast
  ring

theorem w35_three_absent_of_rho {T : Finset ℕ} (h : HargraveGap.rho T < 4 / 3) :
    3 ∉ T := by
  intro h3
  have hsub : ({3} : Finset ℕ) ⊆ T := by simpa using h3
  have hm : HargraveGap.rho ({3} : Finset ℕ) ≤ HargraveGap.rho T := by
    unfold HargraveGap.rho
    refine Finset.prod_le_prod_of_subset_of_one_le hsub ?_ ?_
    · intro i hi; positivity
    · intro i hi hn
      have hn' : (0 : ℚ) ≤ 1 / (i : ℚ) := by positivity
      linarith
  have hbase : HargraveGap.rho ({3} : Finset ℕ) = 4 / 3 := by
    norm_num [HargraveGap.rho]
  rw [hbase] at hm
  exact (not_lt_of_ge hm) h

theorem w35_gamma1_gap {T : Finset ℕ} {b : ℕ} {D : ℚ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : ℚ) ^ 40 ≤ D)
    (hrho : HargraveGap.rho T = 5 * D / (4 * (D + 1)))
    (gap : HargraveGap.TheoremA) : False := by
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℚ) < 2 ^ 40) hD
  have hD1 : 0 < D + 1 := by linarith
  have hlt : HargraveGap.rho T < 4 / 3 := by
    rw [hrho]
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 4 * (D + 1))).mpr
    linarith
  have h3 := w35_three_absent_of_rho hlt
  have hclosed := w35_augmented_closed hT h3 h5 hdiv
  have h := gap _ hclosed
  have hr : HargraveGap.rho (insert 3 (insert 5 T)) = 2 * D / (D + 1) := by
    rw [w35_augmented_rho h3 h5, hrho]
    field_simp [ne_of_gt hD1] <;> ring
  rw [hr] at h
  have hbelow : 2 * D / (D + 1) < 2 := (div_lt_iff₀ hD1).mpr (by linarith)
  have hgap := h.2.1 hbelow
  have heq : 2 - 2 * D / (D + 1) = 2 / (D + 1) := by
    field_simp [ne_of_gt hD1] <;> ring
  rw [heq] at hgap
  have hsmall : (2 : ℚ) / (D + 1) < 1 / 17645000000 := by
    apply (div_lt_iff₀ hD1).mpr
    norm_num at hD ⊢ <;> linarith
  exact (not_lt_of_ge hgap.le) hsmall

theorem w35_gamma2_gap {T : Finset ℕ} {b : ℕ} {D M : ℚ}
    (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ T)
    (hdiv : (∏ p ∈ T, (p + 1)) ∣ 2 ^ b * 5 * ∏ p ∈ T, p)
    (hD : (2 : ℚ) ^ 40 ≤ D) (hDM : D < M)
    (hrho : HargraveGap.rho T = 5 * (D + 1) * M / (4 * D * (M + 1)))
    (gap : HargraveGap.TheoremA) :
    False := by
  have hD0 : 0 < D := lt_of_lt_of_le (by norm_num : (0 : ℚ) < 2 ^ 40) hD
  have hM0 : 0 < M := hD0.trans hDM
  have hD15 : (15 : ℚ) < D := lt_of_lt_of_le (by norm_num : (15 : ℚ) < 2 ^ 40) hD
  have hM1 : 0 < M + 1 := by linarith
  have hden : 0 < D * (M + 1) := mul_pos hD0 hM1
  have hlt : HargraveGap.rho T < 4 / 3 := by
    rw [hrho]
    apply (div_lt_iff₀ (by positivity : (0 : ℚ) < 4 * D * (M + 1))).mpr
    nlinarith [mul_pos (sub_pos.mpr hD15) hM0]
  have h3 := w35_three_absent_of_rho hlt
  have hclosed := w35_augmented_closed hT h3 h5 hdiv
  have h := gap _ hclosed
  have hr : HargraveGap.rho (insert 3 (insert 5 T)) =
      2 * (D + 1) * M / (D * (M + 1)) := by
    rw [w35_augmented_rho h3 h5, hrho]
    field_simp [ne_of_gt hD0, ne_of_gt hM1] <;> ring
  rw [hr] at h
  have habove : 2 < 2 * (D + 1) * M / (D * (M + 1)) :=
    (lt_div_iff₀ hden).mpr (by nlinarith)
  have hgap := h.2.2 habove
  have heq : 2 * (D + 1) * M / (D * (M + 1)) - 2 =
      2 * (M - D) / (D * (M + 1)) := by
    field_simp [ne_of_gt hD0, ne_of_gt hM1] <;> ring
  rw [heq] at hgap
  have hdiff : 2 * (M - D) / (D * (M + 1)) < 2 / D := by
    apply (div_lt_div_iff₀ hden hD0).mpr
    nlinarith [mul_self_pos.mpr hD0.ne']
  have hsmall : (2 : ℚ) / D <
      3279440713572311808638054941250 / 10889035739830310474041831533497555295967 := by
    apply (div_lt_iff₀ hD0).mpr
    norm_num at hD ⊢ <;> linarith
  exact (not_lt_of_ge hgap) (hdiff.trans hsmall)

end OMA.W35
