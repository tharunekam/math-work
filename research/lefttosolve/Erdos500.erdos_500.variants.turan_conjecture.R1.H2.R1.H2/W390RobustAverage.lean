import W390AcceptedRestricted

namespace W390RobustAverage

open W251Density W251Limit W251Sampling W251Symmetry W251ScoreExpectation
open W251SlotProducts W251LocalEnergy

/-- Complement the host bit even when the arguments coincide. -/
def complementBit {n : ℕ} (G : Finset (Finset (Fin n))) (a b c : Fin n) : ℕ :=
  1 - hostEdge G a b c

theorem complementBit_cast {n : ℕ} (G : Finset (Finset (Fin n))) (a b c : Fin n) :
    (complementBit G a b c : ℝ) = 1 - (hostEdge G a b c : ℝ) := by
  rw [complementBit, Nat.cast_sub (hostEdge_le_one G a b c), Nat.cast_one]

theorem rooted_complement_mean {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) :
    mean (rootedEdgeMean (fun a b c => (complementBit G a b c : ℝ))) =
      1 - orderedEdgeProbability G := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let w := fun s : Fin 3 → Fin n => (hostEdge G (s 0) (s 1) (s 2) : ℝ)
  have hw : mean w = orderedEdgeProbability G := by
    have h := rooted_host_edge_mean G hG
    rw [rooted_edge_average, extensionAverage_eq_mean] at h
    exact h
  calc
    _ = mean (fun s : Fin 3 → Fin n => 1 - w s) := by
      rw [rooted_edge_average, extensionAverage_eq_mean]
      simp only [w, complementBit_cast]
    _ = 1 - orderedEdgeProbability G := by
      rw [mean_sub (fun _ : Fin 3 → Fin n => (1 : ℝ)) w, mean_const, hw]

/-- Pointwise six-slot penalties can be averaged over all maps. The factor 720
is the order of the slot permutation group. -/
theorem average_penalty {n : ℕ} (w b : (Fin 6 → Fin n) → ℝ)
    (localBound : ∀ s, (-10224 : ℝ) * b s ≤ 720 * symmetrize w s) :
    (-10224 : ℝ) * extensionAverage 6 n b ≤ 720 * extensionAverage 6 n w := by
  have h : mean (fun s => (-10224 : ℝ) * b s) ≤ mean (fun s => 720 * symmetrize w s) :=
    div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => localBound s) (Nat.cast_nonneg _)
  rw [mean_scale, mean_scale] at h
  rw [← average_symmetrize w]
  simpa only [extensionAverage_eq_mean] using h

/-- Expected defect count controls ordered edge density at every positive host size. -/
theorem ordered_upper_of_penalty {n : ℕ} (hn : 0 < n) (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (b : (Fin 6 → Fin n) → ℕ)
    (localBound : ∀ s, (-10224 : ℝ) * (b s : ℝ) ≤
      720 * symmetrize (fun u => (sampleScore (complementBit G) u : ℝ)) s) :
    orderedEdgeProbability G ≤ 5 / 9 +
      (71 / 200) * extensionAverage 6 n (fun s => (b s : ℝ)) := by
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let e := complementBit G
  let d := rootedEdgeMean (fun a b c => (e a b c : ℝ))
  have bound := average_penalty (fun u => (sampleScore e u : ℝ)) (fun s => (b s : ℝ)) localBound
  rw [score_average_eq n hn e] at bound
  have correction := correction_average_nonneg n e
  have product := edge_product_upper d
  have density : mean d = 1 - orderedEdgeProbability G := rooted_complement_mean hn G hG
  rw [density] at product
  change (-10224 : ℝ) * extensionAverage 6 n (fun s => (b s : ℝ)) ≤
    720 * (72 * mean (fun v => (d v - 4 / 9) * (1 - d v)) -
      extensionAverage 6 n (fun s => (sampleCorrection e s : ℝ))) at bound
  linarith only [bound, product, correction]

/-- Fifteen slot four-sets and 24 orderings per host quartet give the factor 360. -/
theorem ordered_upper_of_quartet_count {n : ℕ} (G : Finset (Finset (Fin n)))
    (hG : G ⊆ Finset.univ.powersetCard 3) (b : (Fin 6 → Fin n) → ℕ) (q : ℕ)
    (localBound : ∀ s, (-10224 : ℝ) * (b s : ℝ) ≤
      720 * symmetrize (fun u => (sampleScore (complementBit G) u : ℝ)) s)
    (expected : extensionAverage 6 n (fun s => (b s : ℝ)) ≤ 360 * (q : ℝ) / (n : ℝ)^4) :
    orderedEdgeProbability G ≤ 5 / 9 + (639 / 5) * (q : ℝ) / (n : ℝ)^4 := by
  by_cases hn : 0 < n
  · calc
      _ ≤ _ := ordered_upper_of_penalty hn G hG b localBound
      _ ≤ 5 / 9 + (71 / 200) * (360 * (q : ℝ) / (n : ℝ)^4) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left expected (by norm_num))
      _ = _ := by ring
  · have hz : n = 0 := by omega
    subst n
    norm_num [orderedEdgeProbability]

end W390RobustAverage
