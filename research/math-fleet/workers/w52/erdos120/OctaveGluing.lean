module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Data.Int.Log
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A countable family of blockers for one positive octave gives a compact avoiding witness. -/

@[expose] public section

open Set MeasureTheory
open scoped NNReal ENNReal

namespace Erdos120.OctaveGluing

/-- A point is removed if it lands in the blocker after rescaling by 2⁻ʲ with either sign. -/
def signedHoles (H : Set ℝ) (j : ℤ) : Set ℝ :=
  {y | y / (2 : ℝ) ^ j ∈ H ∨ -(y / (2 : ℝ) ^ j) ∈ H}

/-- Count only the portion of each mask that is actually removed from the unit interval. -/
noncomputable def restrictedCost (H : ℤ → Set ℝ) : ℝ≥0∞ :=
  ∑' j, volume (Icc 0 1 ∩ signedHoles (H j) j)

theorem exists_dyadic_octave {s : ℝ} (hs : 0 < s) :
    ∃ j : ℤ, s / (2 : ℝ) ^ j ∈ Icc 1 2 := by
  let j := Int.log 2 s
  have hl : (2 : ℝ) ^ j ≤ s := by
    simpa [j] using (Int.zpow_log_le_self (by decide : 1 < 2) hs)
  have hu : s < (2 : ℝ) ^ j * 2 := by
    simpa [j, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)] using
      (Int.lt_zpow_succ_log_self (by decide : 1 < 2) s)
  have hd : (0 : ℝ) < 2 ^ j := zpow_pos (by norm_num) _
  exact ⟨j, (le_div_iff₀ hd).mpr (by simpa using hl),
    (div_le_iff₀ hd).mpr (by simpa [mul_comm] using hu.le)⟩

private theorem positive_octave_hit {A : Set ℝ} {H : ℤ → Set ℝ}
    (h : ∀ j : ℤ, ∀ s ∈ Icc (1 : ℝ) 2, ∀ b : ℝ, ∃ x ∈ A, s * x + b ∈ H j)
    {s : ℝ} (hs : 0 < s) (b : ℝ) :
    ∃ (j : ℤ) (x : ℝ), x ∈ A ∧ (s * x + b) / (2 : ℝ) ^ j ∈ H j := by
  obtain ⟨j, hj⟩ := exists_dyadic_octave hs
  obtain ⟨x, hx, hit⟩ := h j _ hj (b / (2 : ℝ) ^ j)
  have heq : (s * x + b) / (2 : ℝ) ^ j = s / (2 : ℝ) ^ j * x + b / (2 : ℝ) ^ j := by ring
  exact ⟨j, x, hx, heq ▸ hit⟩

/-- The reflected masks give all signs, and the dyadic rescalings give all nonzero magnitudes. -/
theorem hits_all_scales {A : Set ℝ} {H : ℤ → Set ℝ}
    (h : ∀ j : ℤ, ∀ s ∈ Icc (1 : ℝ) 2, ∀ b : ℝ, ∃ x ∈ A, s * x + b ∈ H j)
    {s : ℝ} (hs : s ≠ 0) (b : ℝ) :
    ∃ x ∈ A, s * x + b ∈ ⋃ j, signedHoles (H j) j := by
  rcases lt_or_gt_of_ne hs with hsneg | hspos
  · obtain ⟨j, x, hx, hit⟩ := positive_octave_hit h (neg_pos.mpr hsneg) (-b)
    refine ⟨x, hx, mem_iUnion.mpr ⟨j, Or.inr ?_⟩⟩
    have heq : -((s * x + b) / (2 : ℝ) ^ j) = (-s * x + -b) / (2 : ℝ) ^ j := by ring
    exact heq ▸ hit
  · obtain ⟨j, x, hx, hit⟩ := positive_octave_hit h hspos b
    exact ⟨x, hx, mem_iUnion.mpr ⟨j, Or.inl hit⟩⟩

/-- Arbitrary open octave masks of total restricted cost less than one leave a compact
positive-measure witness. The quantitative estimate permits witnesses arbitrarily close to full
measure when the supplied costs are correspondingly small. -/
theorem exists_compact_witness {A : Set ℝ} (H : ℤ → Set ℝ) (hopen : ∀ j, IsOpen (H j))
    (hit : ∀ j : ℤ, ∀ s ∈ Icc (1 : ℝ) 2, ∀ b : ℝ, ∃ x ∈ A, s * x + b ∈ H j)
    (hcost : restrictedCost H < 1) :
    ∃ E ⊆ Icc (0 : ℝ) 1, IsCompact E ∧ 1 - restrictedCost H ≤ volume E ∧
      0 < volume E ∧ ∀ s b : ℝ, s ≠ 0 → ¬ (fun x => s * x + b) '' A ⊆ E := by
  let I : Set ℝ := Icc 0 1
  let U : Set ℝ := ⋃ j, signedHoles (H j) j
  have ho : IsOpen U := by
    apply isOpen_iUnion
    intro j
    have hc : Continuous (fun x : ℝ => x / (2 : ℝ) ^ j) := continuous_id.div_const _
    exact ((hopen j).preimage hc).union ((hopen j).preimage hc.neg)
  have hle : volume (I ∩ U) ≤ restrictedCost H := by
    change volume (I ∩ ⋃ j, signedHoles (H j) j) ≤ _
    rw [inter_iUnion]
    exact measure_iUnion_le _
  have hpart : volume (I \ U) + volume (I ∩ U) = 1 := by
    simpa [I, Real.volume_Icc] using (measure_sdiff_add_inter (μ := volume) I ho.measurableSet)
  have hbound : 1 - restrictedCost H ≤ volume (I \ U) :=
    tsub_le_iff_right.mpr (hpart.symm.trans_le (add_le_add_right hle _))
  refine ⟨I \ U, sdiff_subset, isCompact_Icc.diff ho, hbound, (tsub_pos_of_lt hcost).trans_le hbound, ?_⟩
  intro s b hs hsub
  obtain ⟨x, hx, hU⟩ := hits_all_scales hit hs b
  exact (hsub ⟨x, hx, rfl⟩).2 hU


/-- Unit periodicity expressed by invariance under integer translations. -/
def UnitPeriodic (H : Set ℝ) : Prop :=
  ∀ x ∈ H, ∀ k : ℤ, x + (k : ℝ) ∈ H

private theorem volume_affine_preimage {a : ℝ} (ha : a ≠ 0) (b : ℝ) (T : Set ℝ) :
    volume ((fun x : ℝ => a * x + b) ⁻¹' T) = ENNReal.ofReal |a⁻¹| * volume T := by
  change volume ((a * ·) ⁻¹' ((· + b) ⁻¹' T)) = _
  rw [Real.volume_preimage_mul_left ha, measure_preimage_add_right]

/-- Each dyadic dilation costs at most a finite multiple of the one-period mass of any
periodic mask. The multiplier depends only on the octave. -/
theorem exists_octave_weight (j : ℤ) :
    ∃ w : ℝ≥0∞, w ≠ ⊤ ∧ ∀ H : Set ℝ, UnitPeriodic H →
      volume (Icc 0 1 ∩ signedHoles H j) ≤ w * volume (Icc 0 1 ∩ H) := by
  classical
  let d : ℝ := (2 : ℝ) ^ j
  have hd : 0 < d := zpow_pos (by norm_num) _
  let N : ℕ := ⌊1 / d⌋₊ + 1
  let c := ENNReal.ofReal d
  refine ⟨(N : ℝ≥0∞) * (c + c), ENNReal.mul_ne_top (by simp) (by simp [c]), ?_⟩
  intro H hp
  let T : Set ℝ := Icc 0 1 ∩ H
  let P (k : ℕ) : Set ℝ := (fun x : ℝ => d⁻¹ * x + -(k : ℝ)) ⁻¹' T
  let M (k : ℕ) : Set ℝ := (fun x : ℝ => -d⁻¹ * x + ((k : ℝ) + 1)) ⁻¹' T
  have hcover : Icc 0 1 ∩ signedHoles H j ⊆ ⋃ k ∈ Finset.range N, P k ∪ M k := by
    rintro x ⟨⟨hx0, hx1⟩, hit⟩
    let u := x / d
    let k : ℕ := ⌊u⌋₊
    have hu : 0 ≤ u := div_nonneg hx0 hd.le
    have hk : k < N := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right hx1 hd.le))
    have hlo : (k : ℝ) ≤ u := Nat.floor_le hu
    have hhi : u < k + 1 := Nat.lt_floor_add_one _
    apply mem_iUnion₂.mpr
    refine ⟨k, Finset.mem_range.mpr hk, ?_⟩
    change u ∈ H ∨ -u ∈ H at hit
    rcases hit with h | h
    · left
      have heq : d⁻¹ * x + -(k : ℝ) = u - k := by dsimp [u]; ring
      change d⁻¹ * x + -(k : ℝ) ∈ T
      rw [heq]
      exact ⟨⟨sub_nonneg.mpr hlo, (sub_lt_iff_lt_add'.mpr hhi).le⟩,
        by simpa [sub_eq_add_neg] using hp u h (-(k : ℤ))⟩
    · right
      have heq : -d⁻¹ * x + ((k : ℝ) + 1) = -u + ((k : ℝ) + 1) := by dsimp [u]; ring
      change -d⁻¹ * x + ((k : ℝ) + 1) ∈ T
      rw [heq]
      exact ⟨⟨by linarith, by linarith⟩, by simpa using hp (-u) h ((k : ℤ) + 1)⟩
  have hP (k : ℕ) : volume (P k) = c * volume T := by
    simpa [P, c, abs_of_pos hd] using volume_affine_preimage (inv_ne_zero hd.ne') (-(k : ℝ)) T
  have hM (k : ℕ) : volume (M k) = c * volume T := by
    simpa [M, c, abs_of_pos hd] using
      volume_affine_preimage (neg_ne_zero.mpr (inv_ne_zero hd.ne')) ((k : ℝ) + 1) T
  calc
    _ ≤ volume (⋃ k ∈ Finset.range N, P k ∪ M k) := measure_mono hcover
    _ ≤ ∑ k ∈ Finset.range N, volume (P k ∪ M k) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _k ∈ Finset.range N, (c + c) * volume T := by
      apply Finset.sum_le_sum
      intro k _
      exact (measure_union_le _ _).trans (by rw [hP, hM, add_mul])
    _ = _ := by simp [T, nsmul_eq_mul, mul_assoc]

/-- Arbitrarily small unit-period octave blockers yield an avoiding compact set in the
unit interval with an arbitrarily small prescribed measure deficit. -/
theorem compact_witness_of_arbitrarily_cheap_periodic_octaves {A : Set ℝ}
    (h : ∀ η : ℝ≥0, 0 < η → ∃ H : Set ℝ, IsOpen H ∧ UnitPeriodic H ∧
      volume (Icc 0 1 ∩ H) ≤ η ∧
      ∀ s ∈ Icc (1 : ℝ) 2, ∀ b : ℝ, ∃ x ∈ A, s * x + b ∈ H)
    {ε : ℝ≥0∞} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ E ⊆ Icc (0 : ℝ) 1, IsCompact E ∧ 1 - ε ≤ volume E ∧ 0 < volume E ∧
      ∀ s b : ℝ, s ≠ 0 → ¬ (fun x => s * x + b) '' A ⊆ E := by
  choose w hfin hw using exists_octave_weight
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_tsum_mul_lt_of_countable hε.ne' w hfin
  choose H ho hp hc hit using fun j => h (δ j) (hδ j)
  have hcost : restrictedCost H < ε :=
    (ENNReal.tsum_le_tsum fun j =>
      (hw j (H j) (hp j)).trans (by gcongr; exact hc j)).trans_lt hsum
  obtain ⟨E, hE, hcompact, hvolume, hpos, hav⟩ :=
    exists_compact_witness H ho hit (hcost.trans_le hε1)
  exact ⟨E, hE, hcompact, (tsub_le_tsub_left hcost.le 1).trans hvolume, hpos, hav⟩

end Erdos120.OctaveGluing

#print axioms Erdos120.OctaveGluing.hits_all_scales
#print axioms Erdos120.OctaveGluing.exists_compact_witness

#print axioms Erdos120.OctaveGluing.exists_octave_weight
#print axioms Erdos120.OctaveGluing.compact_witness_of_arbitrarily_cheap_periodic_octaves
