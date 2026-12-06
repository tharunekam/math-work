import W390Bounded
import W390LabelCardinality
import W390SharpLandmarkParameters

namespace W390ExplicitApproximation

/-- The uniform table size, permitted violation density and first host size. -/
structure Parameters where
  labels : ℕ
  density : ℝ
  threshold : ℕ

/-- Closed parameters for an approximation with ordered-triple error at most εn³. -/
noncomputable def parameters (ε : ℝ) : Parameters :=
  let γ := ε / 256
  let k := W390LandmarkDecay.sampleSize ε
  let l := ⌈32 / ε⌉₊ + 1
  let A := 3 * (k : ℝ) + (l : ℝ)
  let ρ := ε / (32 * (A + 1))
  let τ := 1 / (8 * ((k : ℝ) + (l : ℝ) + 1))
  let q := W390SharpParameters.columnCount ρ
  let m := W390CubicSauer.rowCount q
  let δ₀ := τ * ρ ^ m / (2 * ((m + q + 1 : ℕ) : ℝ) ^ 4)
  { labels := ((m + 1) * 2 ^ m) ^ (k + l) * 2 ^ (k * l)
    density := min δ₀ (ε / (8192 * ((k : ℝ) + 1)))
    threshold := ⌊max (1 / γ) (1 / ρ)⌋₊ + 1 }

/-- The displayed parameters work simultaneously for every sufficiently large
host and every tetrahedron-free three-graph meeting the density bound. -/
theorem valid {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    0 < (parameters ε).density ∧
      ∀ n : ℕ, (parameters ε).threshold ≤ n →
        ∀ G : Finset (Finset (Fin n)), G ⊆ Finset.univ.powersetCard 3 →
          ¬ G.ContainsCompleteHypergraph 3 4 →
          ((W390.singleFour G).card : ℝ) ≤ (parameters ε).density * (n.choose 4 : ℝ) →
          ∃ c : Fin n → Fin (parameters ε).labels,
            ∃ T : Fin (parameters ε).labels → Fin (parameters ε).labels →
                Fin (parameters ε).labels → Bool,
              (W390AnchorBlocks.tripleError (W390Quartets.color G)
                (fun a b d => T (c a) (c b) (c d)) : ℝ) ≤ ε * (n : ℝ)^3 := by
  let γ := ε / 256
  let k := W390LandmarkDecay.sampleSize ε
  let l := ⌈32 / ε⌉₊ + 1
  let A := 3 * (k : ℝ) + (l : ℝ)
  let ρ := ε / (32 * (A + 1))
  let q := W390SharpParameters.columnCount ρ
  let m := W390CubicSauer.rowCount q
  obtain ⟨hk, _hρ, _hρ1, _hτ, _hm, _hq, _hm3, hδ, estimates⟩ :=
    W390Packing.landmark_parameters_sharp hε hε1
  refine ⟨hδ, ?_⟩
  have model := W390Approximation.approximation_of_landmark_parameters ε k l m
    (parameters ε).threshold (parameters ε).density hε hk hδ (fun n hn => by
      obtain ⟨hnpos, hr, hd, scalar, block, covers⟩ := estimates n hn
      exact ⟨hnpos, ⌈γ * (n : ℝ)⌉₊, ⌈ρ * (n : ℝ)⌉₊, hr, hd, scalar, block, covers⟩)
  have labels : Fintype.card (W390AnchorBlocks.AnchorLabel k l m) = (parameters ε).labels :=
    W390LabelCardinality.anchorLabel_card k l m
  intro n hn G hG hfree hfew
  obtain ⟨c, T, hc⟩ := model n hn G hG hfree hfew
  let e := finCongr labels
  refine ⟨fun a => e (c a), fun a b d => T (e.symm a) (e.symm b) (e.symm d), ?_⟩
  simpa only [Equiv.symm_apply_apply] using hc

end W390ExplicitApproximation
