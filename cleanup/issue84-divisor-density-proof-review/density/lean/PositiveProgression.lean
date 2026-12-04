import DeficitApprox

/-! A simple lower bound from multiples of 8!. The stronger progression of multiples
of 210 was recorded by Ivan N. Ianakiev in OEIS A382837 on April 13, 2025. -/

namespace A382837Density

open Finset Filter A071324 A071324.Density A071324.PrimeShell
open scoped Topology

private theorem cutoff_eight : cutoff 8 (Nat.factorial 8) = (533 : ℝ)/840 := by
  have he : ((Icc 1 8).filter (fun d => d ∣ Nat.factorial 8)).sort =
      ([1,2,3,4,5,6,7,8] : List ℕ) := by
    apply (Finset.sortedLT_sort _).eq_of_mem_iff
    · apply List.Pairwise.sortedLT
      decide
    · intro d
      simp only [mem_sort, mem_filter, mem_Icc, List.mem_cons, List.not_mem_nil, or_false]
      constructor
      · intro h
        omega
      · intro h
        have hi : 1 ≤ d ∧ d ≤ 8 := by omega
        exact ⟨hi, Nat.dvd_factorial hi.1 hi.2⟩
  unfold cutoff
  rw [he]
  norm_num [alternatingReciprocals]

private theorem totientCutoff_eight : totientCutoff 8 (Nat.factorial 8) = (8 : ℝ)/35 := by
  have he : (primesBetween 0 8).filter (fun p => p ∣ Nat.factorial 8) = {2,3,5,7} := by decide
  unfold totientCutoff
  rw [he]
  norm_num [primeFactorWeight, Finset.prod_insert]

theorem deficit_factorial_eight_lower {n : ℕ} (hn : 0 < n) (hdiv : Nat.factorial 8 ∣ n) :
    (1 : ℝ)/84 ≤ deficit n := by
  have ha : AgreesThrough 8 n (Nat.factorial 8) := by
    intro d hpos hd
    have h := Nat.dvd_factorial hpos hd
    exact ⟨fun _ => h, fun _ => h.trans hdiv⟩
  have hA := cutoff_error (show 0 < (8 : ℕ) by decide) hn
  have hP := (totientCutoff_sub_ratio_bounds hn 8).1
  rw [cutoff_congr ha, cutoff_eight] at hA
  rw [totientCutoff_congr ha, totientCutoff_eight] at hP
  change |normalizedValue n - (533 : ℝ)/840| ≤ _ at hA
  unfold deficit
  linarith only [(abs_le.mp hA).2,hP]

theorem member_of_factorial_eight_dvd {n : ℕ} (hn : 0 < n) (hdiv : Nat.factorial 8 ∣ n) :
    member n := (member_iff_deficit_pos hn).mpr ((by norm_num : (0 : ℝ) < 1/84).trans_le
      (deficit_factorial_eight_lower hn hdiv))

theorem density_lower_bound_of_tendsto {d : ℝ} (hd : Tendsto frequency atTop (𝓝 d)) :
    1/(Nat.factorial 8 : ℝ) ≤ d := by
  have hp := Nat.factorial_pos 8
  have hc : Tendsto (freq (fun n : ℕ => Nat.factorial 8 ∣ n)) atTop (𝓝 (1/(Nat.factorial 8 : ℝ))) := by
    simpa only [periodMean_dvd _ hp] using tendsto_freq_periodic hp (dvd_periodic _)
  change Tendsto (freq member) atTop (𝓝 d) at hd
  apply le_of_tendsto_of_tendsto hc hd
  exact .of_forall (fun N => freq_mono_positive (fun _ hn h => member_of_factorial_eight_dvd hn h) N)

theorem positive_density_of_exists (h : DensityExists) :
    ∃ d : ℝ, 0 < d ∧ Tendsto frequency atTop (𝓝 d) := by
  obtain ⟨d,hd⟩ := h
  refine ⟨d, ?_, hd⟩
  exact (by positivity : 0 < 1/(Nat.factorial 8 : ℝ)).trans_le (density_lower_bound_of_tendsto hd)

end A382837Density
