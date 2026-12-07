import WeightedFiveDefs

open scoped BigOperators
namespace VegaWeightedFive
noncomputable section
set_option maxRecDepth 16000

private theorem canonicalIndex0 (h : 0 < 5) : (⟨0, h⟩ : Fin 5) = (0 : Fin 5) := rfl
private theorem canonicalIndex1 (h : 1 < 5) : (⟨1, h⟩ : Fin 5) = (1 : Fin 5) := rfl
private theorem canonicalIndex2 (h : 2 < 5) : (⟨2, h⟩ : Fin 5) = (2 : Fin 5) := rfl
private theorem canonicalIndex3 (h : 3 < 5) : (⟨3, h⟩ : Fin 5) = (3 : Fin 5) := rfl
private theorem canonicalIndex4 (h : 4 < 5) : (⟨4, h⟩ : Fin 5) = (4 : Fin 5) := rfl

-- Each row is a real polynomial identity or a strict linear infeasibility.

private theorem row1_0 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ (∅ : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ (∅ : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) (∅ : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row1_1 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 0 := (below 0).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0} : Finset (Fin 5))) =
      d 0 * capacity d 0 + (d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row1_4 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({2} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({2} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({2} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 2 := (below 0).2
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({2} : Finset (Fin 5))) =
      d 0 * capacity d 2 + (d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row1_5 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 2} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 2} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 2} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 0 := (below 0).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 2} : Finset (Fin 5))) =
      d 0 * capacity d 0 + (d 0 * d 3 + d 0 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 0 * d 3 + d 0 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row1_8 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({3} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row1_9 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 3 * capacity d 0 := (below 3).2
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 3} : Finset (Fin 5))) =
      d 3 * capacity d 0 := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  exact bound

private theorem row1_12 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({2, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({2, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({2, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 2 := (below 0).2
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({2, 3} : Finset (Fin 5))) =
      d 0 * capacity d 2 + (d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row1_13 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 2, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 2, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 2, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row1_16 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({4} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({4} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({4} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row1_17 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 4} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 4} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 4} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 0 := (below 0).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 4} : Finset (Fin 5))) =
      d 0 * capacity d 0 + (d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row1_20 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({2, 4} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({2, 4} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({2, 4} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 2 * capacity d 2 := (below 2).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({2, 4} : Finset (Fin 5))) =
      d 2 * capacity d 2 := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  exact bound

private theorem row1_21 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 2, 4} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 2, 4} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 2, 4} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row1_24 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({3, 4} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({3, 4} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({3, 4} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 1 * capacity d 3 := (below 1).2
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({3, 4} : Finset (Fin 5))) =
      d 1 * capacity d 3 + (d 0 * d 0 + d 0 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 0 * d 0 + d 0 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row1_25 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 3, 4} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 3, 4} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 3, 4} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 1 * capacity d 3 := (below 1).2
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 3, 4} : Finset (Fin 5))) =
      d 1 * capacity d 3 + (d 0 * d 0 + d 0 * d 4 + d 1 * d 3 + d 2 * d 3) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 0 * d 0 + d 0 * d 4 + d 1 * d 3 + d 2 * d 3 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row1_28 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({2, 3, 4} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({2, 3, 4} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({2, 3, 4} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 1 * capacity d 3 := (below 1).2
  have identity : energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({2, 3, 4} : Finset (Fin 5))) =
      d 1 * capacity d 3 + (d 0 * d 0 + d 0 * d 4 + d 2 * d 3 + d 2 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 0 * d 0 + d 0 * d 4 + d 2 * d 3 + d 2 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row1_29 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 2, 3, 4} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 2, 3, 4} : Finset (Fin 5)), capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) ({0, 2, 3, 4} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem masks1 : ∀ F : Finset (Fin 5), (1 : Fin 5) ∉ F →
    F = (∅ : Finset (Fin 5)) ∨
    F = ({0} : Finset (Fin 5)) ∨
    F = ({2} : Finset (Fin 5)) ∨
    F = ({0, 2} : Finset (Fin 5)) ∨
    F = ({3} : Finset (Fin 5)) ∨
    F = ({0, 3} : Finset (Fin 5)) ∨
    F = ({2, 3} : Finset (Fin 5)) ∨
    F = ({0, 2, 3} : Finset (Fin 5)) ∨
    F = ({4} : Finset (Fin 5)) ∨
    F = ({0, 4} : Finset (Fin 5)) ∨
    F = ({2, 4} : Finset (Fin 5)) ∨
    F = ({0, 2, 4} : Finset (Fin 5)) ∨
    F = ({3, 4} : Finset (Fin 5)) ∨
    F = ({0, 3, 4} : Finset (Fin 5)) ∨
    F = ({2, 3, 4} : Finset (Fin 5)) ∨
    F = ({0, 2, 3, 4} : Finset (Fin 5)) := by decide +kernel

theorem pivot1_lower (d : Point) (positive : ∀ i, 0 < d i) (K : ℝ) (below : BelowCandidates d K)
    (F : Finset (Fin 5)) (missing : (1 : Fin 5) ∉ F)
    (lo : 0 ≤ total d - ∑ j ∈ F, capacity d j)
    (hi : total d - ∑ j ∈ F, capacity d j ≤ capacity d 1) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (1 : Fin 5) F) := by
  rcases masks1 F missing with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row1_0 d positive K below lo hi
  · exact row1_1 d positive K below lo hi
  · exact row1_4 d positive K below lo hi
  · exact row1_5 d positive K below lo hi
  · exact row1_8 d positive K below lo hi
  · exact row1_9 d positive K below lo hi
  · exact row1_12 d positive K below lo hi
  · exact row1_13 d positive K below lo hi
  · exact row1_16 d positive K below lo hi
  · exact row1_17 d positive K below lo hi
  · exact row1_20 d positive K below lo hi
  · exact row1_21 d positive K below lo hi
  · exact row1_24 d positive K below lo hi
  · exact row1_25 d positive K below lo hi
  · exact row1_28 d positive K below lo hi
  · exact row1_29 d positive K below lo hi

end
end VegaWeightedFive
#print axioms VegaWeightedFive.pivot1_lower
