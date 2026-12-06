import W390ApproximateLinks
import W390SharpPivotCount
import W390SharpHalfParameters

namespace W390Packing

/-- Explicit sharp link covers. The column count depends only on the requested
relative Hamming radius, the row bound is cubic in that column count, and the
displayed forbidden-set density works for every positive host size. -/
theorem approximate_link_covers_sharp {ρ τ : ℝ}
    (hρ : 0 < ρ) (hρ1 : ρ ≤ 1) (hτ : 0 < τ) :
    let q := W390SharpParameters.columnCount ρ
    let m := W390CubicSauer.rowCount q
    let δ : ℝ := τ * ρ ^ m / (2 * ((m + q + 1 : ℕ) : ℝ) ^ 4)
    0 < m ∧ 4 < q ∧ m ≤ q ^ 3 ∧ 0 < δ ∧
      ∀ n : ℕ, 0 < n →
        ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
        ¬ G.ContainsCompleteHypergraph 3 4 →
        ((W390.singleFour G).card : ℝ) ≤ δ * (n.choose 4 : ℝ) →
        ∃ P : Finset (Fin n), (P.card : ℝ) ≤ τ * (n : ℝ) ∧
          ∀ p ∉ P, ∃ C : Finset (Fin n), C.card < m ∧
            (uncovered (pivotRows G p) ⌈ρ * (n : ℝ)⌉₊ C).card <
              ⌈ρ * (n : ℝ)⌉₊ := by
  classical
  obtain ⟨m, q, hqdef, hmdef, hm, hq, hsauer, hm3, hprob⟩ :=
    W390SharpParameters.uniform_half_parameters hρ hρ1
  subst q
  subst m
  let q := W390SharpParameters.columnCount ρ
  let m := W390CubicSauer.rowCount q
  let H : ℝ := (m + q + 1 : ℕ)
  have hH : 0 < H := by dsimp [H]; positivity
  let δ : ℝ := τ * ρ ^ m / (2 * H ^ 4)
  have hδ : 0 < δ := div_pos (mul_pos hτ (pow_pos hρ _)) (by positivity)
  refine ⟨hm, hq, hm3, hδ, ?_⟩
  intro n hn G hG hfree hfew
  let d := ⌈ρ * (n : ℝ)⌉₊
  have hd : ρ * (n : ℝ) ≤ (d : ℝ) := Nat.le_ceil _
  have hdn : d ≤ n := Nat.ceil_le.mpr (by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hρ1 (Nat.cast_nonneg n : (0 : ℝ) ≤ n))
  let P := badLinkPivots G d m d
  have hnat := total_pivot_bound_sharp G hG P d m q d
    (fun _ hp => (Finset.mem_filter.mp hp).2) hsauer (hprob n d hn hdn hd).le
  rw [violations_eq_singleFour G hG hfree] at hnat
  have hchoose : (n.choose 4 : ℝ) ≤ (n : ℝ) ^ 4 := by
    exact_mod_cast Nat.choose_le_pow n 4
  have hslots : 4 ≤ m + q + 1 := by
    have hq' : 4 < q := hq
    omega
  have hcount := normalize_pivot_count hn hslots hρ hd
    (hfew.trans (mul_le_mul_of_nonneg_left hchoose hδ.le)) hnat
  have hδprod : 2 * δ * H ^ 4 = τ * ρ ^ m := by
    calc
      _ = δ * (2 * H ^ 4) := by ring
      _ = _ := div_mul_cancel₀ _ (by positivity)
  refine ⟨P, ?_, ?_⟩
  · have hscaled : (P.card : ℝ) * ρ ^ m ≤ (τ * (n : ℝ)) * ρ ^ m := by
      calc
        _ ≤ 2 * δ * H ^ 4 * (n : ℝ) := hcount
        _ = _ := by rw [hδprod]; ring
    by_contra! h
    exact (not_lt_of_ge hscaled) (mul_lt_mul_of_pos_right h (pow_pos hρ _))
  · intro p hp
    by_contra! h
    apply hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

end W390Packing
