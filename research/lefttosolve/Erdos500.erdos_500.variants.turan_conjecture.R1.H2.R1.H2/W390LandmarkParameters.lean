import W390ApproximateLinks

namespace W390Packing

open Filter Topology

/-- Simultaneous landmark and link-cover parameters, chosen independently of the
host size and of the particular three-graph. The two displayed errors are respectively
the landmark expectation per ordered triple and the coupling error per ordered pair. -/
theorem landmark_parameters (ε : ℝ) (hε : 0 < ε) :
    ∃ k l m N : ℕ, 0 < k ∧ 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, N ≤ n →
      0 < n ∧ ∃ r d : ℕ, r ≤ n ∧ d ≤ n ∧
        256 * (k : ℝ) * δ + 4 * (r : ℝ) / (n : ℝ) + 1 / ((l : ℝ) + 1) +
            2 * (1 - (r : ℝ) / (n : ℝ)) ^ k < ε / 4 ∧
        (3 * (k : ℝ) + (l : ℝ)) * (2 * (d : ℝ)) ≤ (ε / 2) * (n : ℝ) ∧
        ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
          ¬ G.ContainsCompleteHypergraph 3 4 →
          ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
          ∃ P : Finset (Fin n),
            (P.card : ℝ) ≤ (1 / (8 * ((k : ℝ) + (l : ℝ) + 1))) * (n : ℝ) ∧
            ∀ p ∉ P, ∃ C : Finset (Fin n), C.card < m ∧
              (uncovered (pivotRows G p) d C).card < d := by
  let γ := min (1 / 2 : ℝ) (ε / 256)
  have hγ : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ1 : γ ≤ 1 / 2 := min_le_left _ _
  have hγε : γ ≤ ε / 256 := min_le_right _ _
  have hrng : |1 - γ| < 1 := by rw [abs_of_nonneg (by linarith : 0 ≤ 1 - γ)]; linarith
  have hlim : Tendsto (fun k : ℕ => (1 - γ) ^ k) atTop (𝓝 0) := by
    simpa only [pow_zero, one_mul] using
      tendsto_pow_const_mul_const_pow_of_abs_lt_one 0 hrng
  have hev : ∀ᶠ k : ℕ in atTop, (1 - γ) ^ k < ε / 64 :=
    hlim (Iio_mem_nhds (by positivity : 0 < ε / 64))
  obtain ⟨k, hdec, hk⟩ := (hev.and (eventually_gt_atTop (0 : ℕ))).exists
  obtain ⟨l, hl⟩ := exists_nat_gt (32 / ε)
  have hrec : 1 / ((l : ℝ) + 1) < ε / 32 := by
    have hh := (div_lt_iff₀ hε).mp hl
    apply (div_lt_iff₀ (by positivity : 0 < (l : ℝ) + 1)).mpr
    linarith
  let A : ℝ := 3 * (k : ℝ) + (l : ℝ)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  let ρ := min (1 / 2 : ℝ) (ε / (32 * (A + 1)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hρscale : ρ * (32 * (A + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let τ : ℝ := 1 / (8 * ((k : ℝ) + (l : ℝ) + 1))
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨m, hm, δ₀, hδ₀, hcover⟩ := approximate_link_covers hρ hρ1 hτ
  let δ := min δ₀ (ε / (8192 * ((k : ℝ) + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hsmall : δ * (8192 * ((k : ℝ) + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hbad : 256 * (k : ℝ) * δ ≤ ε / 32 := by linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / γ) (1 / ρ))
  refine ⟨k, l, m, N, hk, hm, δ, hδ, ?_⟩
  intro n hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hng : 1 / γ < (n : ℝ) := ((le_max_left _ _).trans_lt hN).trans_le hcast
  have hnr : 1 / ρ < (n : ℝ) := ((le_max_right _ _).trans_lt hN).trans_le hcast
  have hpos : (0 : ℝ) < (n : ℝ) := (div_pos one_pos hγ).trans hng
  have hnpos : 0 < n := by exact_mod_cast hpos
  let r := ⌈γ * (n : ℝ)⌉₊
  let d := ⌈ρ * (n : ℝ)⌉₊
  have hrle : r ≤ n := Nat.ceil_le.mpr (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (show γ ≤ 1 by linarith) hpos.le)
  have hdle : d ≤ n := Nat.ceil_le.mpr (by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hρ1 hpos.le)
  have hru : (r : ℝ) ≤ 2 * γ * (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (mul_nonneg hγ.le hpos.le)
    have h1 := (div_lt_iff₀ hγ).mp hng
    change (⌈γ * (n : ℝ)⌉₊ : ℝ) ≤ _
    linarith
  have hdu : (d : ℝ) ≤ 2 * ρ * (n : ℝ) := by
    have hlt := Nat.ceil_lt_add_one (mul_nonneg hρ.le hpos.le)
    have h1 := (div_lt_iff₀ hρ).mp hnr
    change (⌈ρ * (n : ℝ)⌉₊ : ℝ) ≤ _
    linarith
  have hlo : γ ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hpos).mpr (Nat.le_ceil _)
  have hhi : (r : ℝ) / (n : ℝ) ≤ 2 * γ := (div_le_iff₀ hpos).mpr hru
  have hratio : (r : ℝ) / (n : ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by
    simpa only [one_mul] using (show (r : ℝ) ≤ (n : ℝ) by exact_mod_cast hrle))
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hratio) (sub_le_sub_left hlo 1) k
  have hforce : 4 * (r : ℝ) / (n : ℝ) ≤ ε / 32 := by rw [mul_div_assoc]; linarith
  refine ⟨hnpos, r, d, hrle, hdle, ?_, ?_, ?_⟩
  · linarith
  · have hcoef : A * (4 * ρ) ≤ ε / 2 := by linarith
    calc
      A * (2 * (d : ℝ)) ≤ A * (2 * (2 * ρ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu (by norm_num)) hA
      _ = A * (4 * ρ) * (n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hpos.le
  · intro G hG hfree hsingle
    exact hcover n hnpos G hG hfree (hsingle.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg _)))

end W390Packing
