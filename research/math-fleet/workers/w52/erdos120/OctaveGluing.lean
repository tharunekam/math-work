module

public import Mathlib.Data.Int.Log
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-! A countable family of blockers for one positive octave gives a compact avoiding witness. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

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

end Erdos120.OctaveGluing

#print axioms Erdos120.OctaveGluing.hits_all_scales
#print axioms Erdos120.OctaveGluing.exists_compact_witness
