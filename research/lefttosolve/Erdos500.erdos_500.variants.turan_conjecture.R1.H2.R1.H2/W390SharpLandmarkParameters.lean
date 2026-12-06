import W390LandmarkDecay
import W390SharpApproximateLinks

namespace W390Packing

private theorem ceil_radius_bounds {n : ℕ} {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hn : 1 / s < (n : ℝ)) :
    ⌈s * (n : ℝ)⌉₊ ≤ n ∧ (⌈s * (n : ℝ)⌉₊ : ℝ) ≤ 2 * s * (n : ℝ) := by
  have hnpos : (0 : ℝ) < n := (div_pos one_pos hs).trans hn
  refine ⟨Nat.ceil_le.mpr ?_, ?_⟩
  · simpa only [one_mul] using mul_le_mul_of_nonneg_right hs1 hnpos.le
  · have upper := Nat.ceil_lt_add_one (mul_nonneg hs.le hnpos.le)
    have lower := (div_lt_iff₀ hs).mp hn
    linarith only [upper, lower]

/-- Explicit sample, cover, density and host-size parameters for the landmark
estimate. For each admissible host size the two displayed radii are the actual
rounded radii at which the estimates hold. -/
theorem landmark_parameters_sharp {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    let γ := ε / 256
    let k := W390LandmarkDecay.sampleSize ε
    let l := ⌈32 / ε⌉₊ + 1
    let A := 3 * (k : ℝ) + (l : ℝ)
    let ρ := ε / (32 * (A + 1))
    let τ := 1 / (8 * ((k : ℝ) + (l : ℝ) + 1))
    let q := W390SharpParameters.columnCount ρ
    let m := W390CubicSauer.rowCount q
    let δ₀ := τ * ρ ^ m / (2 * ((m + q + 1 : ℕ) : ℝ) ^ 4)
    let δ := min δ₀ (ε / (8192 * ((k : ℝ) + 1)))
    let N := ⌊max (1 / γ) (1 / ρ)⌋₊ + 1
    0 < k ∧ 0 < ρ ∧ ρ ≤ 1 ∧ 0 < τ ∧ 0 < m ∧ 4 < q ∧ m ≤ q ^ 3 ∧ 0 < δ ∧
      ∀ n : ℕ, N ≤ n →
        let r := ⌈γ * (n : ℝ)⌉₊
        let d := ⌈ρ * (n : ℝ)⌉₊
        0 < n ∧ r ≤ n ∧ d ≤ n ∧
          256 * (k : ℝ) * δ + 4 * (r : ℝ) / (n : ℝ) + 1 / ((l : ℝ) + 1) +
              2 * (1 - (r : ℝ) / (n : ℝ)) ^ k < ε / 4 ∧
          A * (2 * (d : ℝ)) ≤ (ε / 2) * (n : ℝ) ∧
          ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
            ¬ G.ContainsCompleteHypergraph 3 4 →
            ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
            ∃ P : Finset (Fin n), (P.card : ℝ) ≤ τ * (n : ℝ) ∧
              ∀ p ∉ P, ∃ C : Finset (Fin n), C.card < m ∧
                (uncovered (pivotRows G p) d C).card < d := by
  let γ := ε / 256
  let k := W390LandmarkDecay.sampleSize ε
  let l := ⌈32 / ε⌉₊ + 1
  let A := 3 * (k : ℝ) + (l : ℝ)
  let ρ := ε / (32 * (A + 1))
  let τ := 1 / (8 * ((k : ℝ) + (l : ℝ) + 1))
  let q := W390SharpParameters.columnCount ρ
  let m := W390CubicSauer.rowCount q
  let δ₀ := τ * ρ ^ m / (2 * ((m + q + 1 : ℕ) : ℝ) ^ 4)
  let δ := min δ₀ (ε / (8192 * ((k : ℝ) + 1)))
  let N := ⌊max (1 / γ) (1 / ρ)⌋₊ + 1
  obtain ⟨hk, hhalf, hstrict⟩ := W390LandmarkDecay.sample_decay hε hε1
  have hdec : (1 - γ) ^ k < ε / 64 := hhalf.trans_lt hstrict
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ ≤ 1 := by dsimp [γ]; linarith only [hε1]
  have hl : 32 / ε < (l : ℝ) := by
    change 32 / ε < ((⌈32 / ε⌉₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.le_ceil (32 / ε)]
  have hrec : 1 / ((l : ℝ) + 1) < ε / 32 := by
    have hh := (div_lt_iff₀ hε).mp hl
    apply (div_lt_iff₀ (by positivity : 0 < (l : ℝ) + 1)).mpr
    linarith only [hh, hε]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ ≤ 1 := by
    change ε / (32 * (A + 1)) ≤ 1
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hε1, hA]
  have hρscale : ρ * (32 * (A + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  obtain ⟨hm, hq, hm3, hδ₀, hcover⟩ := approximate_link_covers_sharp hρ hρ1 hτ
  have hδ : 0 < δ := lt_min hδ₀ (by positivity)
  have hscale : δ * (8192 * ((k : ℝ) + 1)) ≤ ε :=
    (le_div_iff₀ (by positivity)).mp (min_le_right δ₀ _)
  have hbad : 256 * (k : ℝ) * δ ≤ ε / 32 := by linarith only [hscale, hδ.le]
  have hN : max (1 / γ) (1 / ρ) < (N : ℝ) := by
    change _ < ((⌊max (1 / γ) (1 / ρ)⌋₊ + 1 : ℕ) : ℝ)
    rw [Nat.cast_add, Nat.cast_one]
    exact Nat.lt_floor_add_one _
  refine ⟨hk, hρ, hρ1, hτ, hm, hq, hm3, hδ, ?_⟩
  intro n hn
  have hcast : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (show N ≤ n from hn)
  have hng := ((le_max_left (1 / γ) (1 / ρ)).trans_lt hN).trans_le hcast
  have hnr := ((le_max_right (1 / γ) (1 / ρ)).trans_lt hN).trans_le hcast
  have hpos := (div_pos one_pos hγ).trans hng
  have hnpos : 0 < n := by exact_mod_cast hpos
  let r := ⌈γ * (n : ℝ)⌉₊
  let d := ⌈ρ * (n : ℝ)⌉₊
  obtain ⟨hrle, hru⟩ := ceil_radius_bounds hγ hγ1 hng
  obtain ⟨hdle, hdu⟩ := ceil_radius_bounds hρ hρ1 hnr
  have hlo : γ ≤ (r : ℝ) / (n : ℝ) := (le_div_iff₀ hpos).mpr (Nat.le_ceil _)
  have hhi : (r : ℝ) / (n : ℝ) ≤ 2 * γ := (div_le_iff₀ hpos).mpr hru
  have hratio : (r : ℝ) / (n : ℝ) ≤ 1 := (div_le_iff₀ hpos).mpr (by
    simpa only [one_mul] using (show (r : ℝ) ≤ (n : ℝ) by exact_mod_cast hrle))
  have hpow := pow_le_pow_left₀ (sub_nonneg.mpr hratio) (sub_le_sub_left hlo 1) k
  have hforce : 4 * (r : ℝ) / (n : ℝ) ≤ ε / 32 := by
    rw [mul_div_assoc]
    linarith only [hhi, show γ ≤ ε / 256 from le_rfl]
  refine ⟨hnpos, hrle, hdle, ?_, ?_, ?_⟩
  · linarith only [hbad, hforce, hrec, hpow, hdec, hε]
  · have hcoef : A * (4 * ρ) ≤ ε / 2 := by linarith only [hρscale, hρ.le, hε.le]
    calc
      A * (2 * (d : ℝ)) ≤ A * (2 * (2 * ρ * (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdu (by norm_num)) hA
      _ = A * (4 * ρ) * (n : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hpos.le
  · intro G hG hfree hsingle
    exact hcover n hnpos G hG hfree (hsingle.trans
      (mul_le_mul_of_nonneg_right (min_le_left δ₀ _) (Nat.cast_nonneg _)))

end W390Packing
