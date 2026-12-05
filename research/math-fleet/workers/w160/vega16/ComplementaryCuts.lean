import W160Mask

namespace W160VegaRounding

private def leftCut : V → Bool
  | .inl p => p.val == 0 || p.val == 1 || p.val == 2 || p.val == 6 || p.val == 7
  | .inr t => t.val == 1 || t.val == 4 || t.val == 6

private def cutEdges (b : Bool) (x y : V) : ℕ :=
  if adj x y ∧ leftCut x = b ∧ leftCut y = b then 1 else 0

set_option maxRecDepth 10000 in
private theorem cutEdgeCount (b : Bool) : ∑ x, ∑ y, cutEdges b x y = 8 := by
  cases b <;> decide +kernel

private noncomputable def part (b : Bool) (w : V → ℝ) (x : V) : ℝ :=
  if leftCut x = b then w x else 0

private theorem partSum (w : V → ℝ) :
    (∑ x, part true w x) + (∑ x, part false w x) = ∑ x, w x := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  cases h : leftCut x <;> simp [part, h]

private theorem energyOnCut (b : Bool) (s : V → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hs : ∀ x, 0 ≤ s x ∧ s x ≤ M)
    (hz : ∀ x, leftCut x ≠ b → s x = 0) : energy s ≤ 8 * (M * M) := by
  have bound (x y : V) :
      (if adj x y then s x * s y else 0) ≤ (cutEdges b x y : ℝ) * (M * M) := by
    by_cases ha : adj x y
    · by_cases hx : leftCut x = b
      · by_cases hy : leftCut y = b
        · simpa [cutEdges, ha, hx, hy] using
            (mul_le_mul (hs x).2 (hs y).2 (hs y).1 hM)
        · simp [cutEdges, ha, hx, hy, hz y hy]
      · simp [cutEdges, ha, hx, hz x hx]
    · simp [cutEdges, ha]
  have total : (∑ x, ∑ y, (cutEdges b x y : ℝ)) = 8 := by
    exact_mod_cast cutEdgeCount b
  calc
    energy s ≤ ∑ x, ∑ y, (cutEdges b x y : ℝ) * (M * M) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => bound x y
    _ = (∑ x, ∑ y, (cutEdges b x y : ℝ)) * (M * M) := by
      simp only [Finset.sum_mul]
    _ = 8 * (M * M) := by rw [total]

/-- The two complementary eight-vertex sets each induce four undirected
edges. Whichever side has at least half the mass can be scaled down to half. -/
theorem sparseHalfOfMaximum (w : V → ℝ) (M : ℝ) (hM : 0 ≤ M)
    (hw : ∀ x, 0 ≤ w x ∧ w x ≤ M) (hwMass : ∑ x, w x = 1)
    (hsmall : 200 * (M * M) ≤ 1) :
    ∃ (I : Finset V) (j : V), j ∉ I ∧ (∑ x ∈ I, w x) ≤ 1 / 2 ∧
      1 / 2 - (∑ x ∈ I, w x) ≤ w j ∧ 25 * energy (choose w I j) ≤ 1 := by
  classical
  obtain ⟨b, hb⟩ : ∃ b : Bool, (1 / 2 : ℝ) ≤ ∑ x, part b w x := by
    by_cases h : (1 / 2 : ℝ) ≤ ∑ x, part true w x
    · exact ⟨true, h⟩
    · refine ⟨false, ?_⟩
      have htotal := (partSum w).trans hwMass
      linarith
  let T : ℝ := ∑ x, part b w x
  have hT : 0 < T := by change 0 < ∑ x, part b w x; linarith
  let k : ℝ := (1 / 2) / T
  have hk0 : 0 ≤ k := div_nonneg (by norm_num) hT.le
  have hk1 : k ≤ 1 := (div_le_iff₀ hT).2 (by simpa [T] using hb)
  let s : V → ℝ := fun x => k * part b w x
  have hs (x : V) : 0 ≤ s x ∧ s x ≤ w x := by
    by_cases hx : leftCut x = b
    · simpa [s, part, hx] using
        And.intro (mul_nonneg hk0 (hw x).1) (mul_le_of_le_one_left (hw x).1 hk1)
    · simp [s, part, hx, (hw x).1]
  have hm : ∑ x, s x = 1 / 2 := by
    change (∑ x, k * part b w x) = 1 / 2
    rw [← Finset.mul_sum]
    change (1 / 2 / T) * T = 1 / 2
    exact div_mul_cancel₀ _ hT.ne'
  have he := energyOnCut b s M hM (fun x => ⟨(hs x).1, (hs x).2.trans (hw x).2⟩)
    (fun x hx => by simp [s, part, hx])
  apply mask_of_half w s hs hm
  linarith

end W160VegaRounding
