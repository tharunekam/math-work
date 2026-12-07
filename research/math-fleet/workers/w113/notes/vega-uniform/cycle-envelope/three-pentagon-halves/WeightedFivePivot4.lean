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

private theorem row4_0 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ (∅ : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ (∅ : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) (∅ : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row4_1 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 0 := (below 0).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0} : Finset (Fin 5))) =
      d 0 * capacity d 0 + (d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row4_2 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({1} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({1} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({1} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row4_3 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 1} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 1} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 1} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 0 := (below 0).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 1} : Finset (Fin 5))) =
      d 0 * capacity d 0 + (d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 1 * d 3 + d 1 * d 4 + d 2 * d 3 + d 2 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row4_4 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({2} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({2} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({2} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row4_5 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 2} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 2} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 2} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 0 := (below 0).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 2} : Finset (Fin 5))) =
      d 0 * capacity d 0 := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  exact bound

private theorem row4_6 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({1, 2} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({1, 2} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({1, 2} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 2 * capacity d 2 := (below 2).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({1, 2} : Finset (Fin 5))) =
      d 2 * capacity d 2 + (d 3 * d 3 + d 3 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 3 * d 3 + d 3 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row4_7 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 1, 2} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 1, 2} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 1, 2} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 0 := (below 0).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 1, 2} : Finset (Fin 5))) =
      d 0 * capacity d 0 + (d 2 * d 3 + d 2 * d 4 + d 3 * d 3 + d 3 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 2 * d 3 + d 2 * d 4 + d 3 * d 3 + d 3 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row4_8 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({3} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 0 := (below 0).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({3} : Finset (Fin 5))) =
      d 0 * capacity d 0 + (d 0 * d 3 + d 1 * d 4 + d 2 * d 4 + d 3 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 0 * d 3 + d 1 * d 4 + d 2 * d 4 + d 3 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row4_9 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 3 * capacity d 0 := (below 3).2
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 3} : Finset (Fin 5))) =
      d 3 * capacity d 0 + (d 0 * d 3 + d 3 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 0 * d 3 + d 3 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row4_10 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({1, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({1, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({1, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 1 * capacity d 3 := (below 1).2
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({1, 3} : Finset (Fin 5))) =
      d 1 * capacity d 3 := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  exact bound

private theorem row4_11 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 1, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 1, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 1, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row4_12 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({2, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({2, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({2, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 0 * capacity d 0 := (below 0).1
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({2, 3} : Finset (Fin 5))) =
      d 0 * capacity d 0 + (d 0 * d 3 + d 1 * d 4 + d 2 * d 4 + d 3 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 0 * d 3 + d 1 * d 4 + d 2 * d 4 + d 3 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row4_13 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 2, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 2, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 2, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem row4_14 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({1, 2, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({1, 2, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({1, 2, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  have bound : K ≤ d 1 * capacity d 3 := (below 1).2
  have identity : energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({1, 2, 3} : Finset (Fin 5))) =
      d 1 * capacity d 3 + (d 2 * d 3 + d 2 * d 4 + d 3 * d 3 + d 3 * d 4) := by
    norm_num [energy, VegaBox.policy, total, capacity, hop, Finset.sum_insert, Fin.ext_iff] <;>
      simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] <;> ring
  rw [identity]
  have nn : 0 ≤ d 2 * d 3 + d 2 * d 4 + d 3 * d 3 + d 3 * d 4 := by positivity
  exact bound.trans (le_add_of_nonneg_right nn)

private theorem row4_15 (d : Point) (positive : ∀ i, 0 < d i)
    (K : ℝ) (below : BelowCandidates d K)
    (lo : 0 ≤ total d - ∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), capacity d j)
    (hi : total d - ∑ j ∈ ({0, 1, 2, 3} : Finset (Fin 5)), capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) ({0, 1, 2, 3} : Finset (Fin 5))) := by
  have h0 := positive 0
  have h1 := positive 1
  have h2 := positive 2
  have h3 := positive 3
  have h4 := positive 4
  exfalso
  norm_num [total, capacity, hop, Finset.sum_insert, Fin.ext_iff] at lo hi <;>
    simp only [canonicalIndex0, canonicalIndex1, canonicalIndex2, canonicalIndex3, canonicalIndex4] at lo hi <;>
    linarith only [lo, hi, h0, h1, h2, h3, h4]

private theorem masks4 : ∀ F : Finset (Fin 5), (4 : Fin 5) ∉ F →
    F = (∅ : Finset (Fin 5)) ∨
    F = ({0} : Finset (Fin 5)) ∨
    F = ({1} : Finset (Fin 5)) ∨
    F = ({0, 1} : Finset (Fin 5)) ∨
    F = ({2} : Finset (Fin 5)) ∨
    F = ({0, 2} : Finset (Fin 5)) ∨
    F = ({1, 2} : Finset (Fin 5)) ∨
    F = ({0, 1, 2} : Finset (Fin 5)) ∨
    F = ({3} : Finset (Fin 5)) ∨
    F = ({0, 3} : Finset (Fin 5)) ∨
    F = ({1, 3} : Finset (Fin 5)) ∨
    F = ({0, 1, 3} : Finset (Fin 5)) ∨
    F = ({2, 3} : Finset (Fin 5)) ∨
    F = ({0, 2, 3} : Finset (Fin 5)) ∨
    F = ({1, 2, 3} : Finset (Fin 5)) ∨
    F = ({0, 1, 2, 3} : Finset (Fin 5)) := by decide +kernel

theorem pivot4_lower (d : Point) (positive : ∀ i, 0 < d i) (K : ℝ) (below : BelowCandidates d K)
    (F : Finset (Fin 5)) (missing : (4 : Fin 5) ∉ F)
    (lo : 0 ≤ total d - ∑ j ∈ F, capacity d j)
    (hi : total d - ∑ j ∈ F, capacity d j ≤ capacity d 4) :
    K ≤ energy (VegaBox.policy (capacity d) (total d) (4 : Fin 5) F) := by
  rcases masks4 F missing with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row4_0 d positive K below lo hi
  · exact row4_1 d positive K below lo hi
  · exact row4_2 d positive K below lo hi
  · exact row4_3 d positive K below lo hi
  · exact row4_4 d positive K below lo hi
  · exact row4_5 d positive K below lo hi
  · exact row4_6 d positive K below lo hi
  · exact row4_7 d positive K below lo hi
  · exact row4_8 d positive K below lo hi
  · exact row4_9 d positive K below lo hi
  · exact row4_10 d positive K below lo hi
  · exact row4_11 d positive K below lo hi
  · exact row4_12 d positive K below lo hi
  · exact row4_13 d positive K below lo hi
  · exact row4_14 d positive K below lo hi
  · exact row4_15 d positive K below lo hi

end
end VegaWeightedFive
#print axioms VegaWeightedFive.pivot4_lower
