module

public import SlopeNeighborhoods
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

open Filter Topology Set MeasureTheory
open scoped NNReal ENNReal

namespace Erdos120Research

/-- The finite part of an open periodic arc needed inside the unit interval. -/
def unitArcWindows (F : ℕ) (η : ℝ) : Set ℝ :=
  ⋃ j : Fin F, Ioo ((j.val : ℝ) / F) (((j.val : ℝ) + η) / F)

/-- F windows of width η/F remove at most η of Lebesgue measure. -/
theorem unitArcWindows_cost {F : ℕ} (hF : 0 < F) {η : ℝ} (hη : 0 ≤ η) :
    volume (unitArcWindows F η) ≤ ENNReal.ofReal η := by
  have hFr : 0 < (F : ℝ) := by exact_mod_cast hF
  calc
    _ ≤ ∑ j : Fin F, volume (Ioo ((j.val : ℝ)/F) (((j.val : ℝ)+η)/F)) :=
      measure_iUnion_fintype_le _ _
    _ = ∑ _j : Fin F, ENNReal.ofReal (η/F) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Real.volume_Ioo, ← sub_div, add_sub_cancel_left]
    _ = ENNReal.ofReal η := by
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => div_nonneg hη hFr.le)]
      congr 1
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp

private theorem mem_unitArcWindows_of_phase {F : ℕ} (hF : 0 < F)
    {η x : ℝ} (hη : η ≤ 1) (hx : x ∈ Icc (0 : ℝ) 1) {z : ℤ}
    (hL : (z : ℝ) < (F : ℝ) * x) (hR : (F : ℝ) * x < (z : ℝ) + η) :
    x ∈ unitArcWindows F η := by
  have hFr : 0 < (F : ℝ) := by exact_mod_cast hF
  have h1 : (-1:ℝ) < z := by linarith [mul_nonneg hFr.le hx.1]
  have h2 : (z : ℝ) < F := by linarith [mul_le_mul_of_nonneg_left hx.2 hFr.le]
  have hi : (-1:ℤ) < z := by exact_mod_cast h1
  have hj : z < (F : ℤ) := by exact_mod_cast h2
  let j : Fin F := ⟨z.toNat, by omega⟩
  have hjz : (j.val : ℤ) = z := Int.toNat_of_nonneg (by omega)
  have hjr : (j.val : ℝ) = (z : ℝ) := by exact_mod_cast hjz
  refine mem_iUnion.mpr ⟨j, ?_⟩
  change (j.val : ℝ)/F < x ∧ x < ((j.val : ℝ)+η)/F
  rw [hjr, div_lt_iff₀ hFr, lt_div_iff₀ hFr, mul_comm x]
  exact ⟨hL, hR⟩

private theorem cheap_slope_neighborhood {a : ℕ → ℝ}
    (ha : ∀ k, 0 < a k) (hzero : Tendsto a atTop (𝓝 0))
    {s : ℝ} (hs : s ≠ 0) (δ : ℝ≥0) (hδ : 0 < δ) :
    ∃ H V : Set ℝ, IsOpen H ∧ IsOpen V ∧ s ∈ V ∧ volume H ≤ δ ∧
      ∀ t ∈ V, ∀ b : ℝ, ∃ n : ℕ, b+t*a n ∉ Icc (0 : ℝ) 1 \ H := by
  let η : ℝ := min (δ : ℝ) 1
  have hη : 0 < η := lt_min (by exact_mod_cast hδ) zero_lt_one
  obtain ⟨M, g, _, _, hinter⟩ :=
    open_set_of_blocked_slopes ha hzero 1 (fun _ => s) (fun _ => hs) η hη
  obtain ⟨f, hf, _, V, hV, hsV, hhit⟩ := hinter 0
  lift f to ℕ using hf.le
  have hF : 0 < f := by exact_mod_cast hf
  refine ⟨unitArcWindows f η, V, isOpen_iUnion (fun _ => isOpen_Ioo), hV, hsV 0, ?_, ?_⟩
  · exact (unitArcWindows_cost hF hη.le).trans (by
      rw [← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · intro t ht b
    obtain ⟨i, hits⟩ := hhit t ht
    obtain ⟨j, z, hL, hR⟩ := hits b
    push_cast at hL hR
    refine ⟨g (i,j), ?_⟩
    intro hx
    exact hx.2 (mem_unitArcWindows_of_phase hF (min_le_right _ _) hx.1 hL hR)

/-- A single compact set of near-full measure avoids every translation of the
pattern at all the prescribed countably many slopes and on an open set
containing them. The open set and compact witness are common to the family. -/
theorem compact_avoids_countable_slopes {ι : Type*} [Countable ι] {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hzero : Tendsto a atTop (𝓝 0))
    (s : ι → ℝ) (hs : ∀ i, s i ≠ 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K U : Set ℝ, K ⊆ Icc (0 : ℝ) 1 ∧ IsCompact K ∧
      1 - ε ≤ volume K ∧ 0 < volume K ∧ IsOpen U ∧ (∀ i, s i ∈ U) ∧
      ∀ t ∈ U, ∀ b : ℝ, ¬ (fun x => t*x+b) '' Set.range a ⊆ K := by
  classical
  let e := min ε 1
  have he : 0 < e := lt_min hε zero_lt_one
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable he.ne' ι
  choose H V ho hv hsV hc hh using fun i => cheap_slope_neighborhood ha hzero (hs i) (δ i) (hδ i)
  let I : Set ℝ := Icc 0 1
  let W := ⋃ i, H i
  have hW : IsOpen W := isOpen_iUnion ho
  have hcost : volume (I ∩ W) < e :=
    ((measure_mono inter_subset_right).trans (measure_iUnion_le H)).trans_lt
      ((ENNReal.tsum_le_tsum hc).trans_lt hsum)
  have hpart : volume (I \ W) + volume (I ∩ W) = 1 := by
    simpa [I, Real.volume_Icc] using (measure_sdiff_add_inter (μ := volume) I hW.measurableSet)
  have hbound : 1 - volume (I ∩ W) ≤ volume (I \ W) :=
    tsub_le_iff_right.mpr hpart.symm.le
  refine ⟨I \ W, ⋃ i, V i, sdiff_subset, isCompact_Icc.diff hW,
    (tsub_le_tsub_left (hcost.le.trans (min_le_left _ _)) 1).trans hbound,
    (tsub_pos_of_lt (hcost.trans_le (min_le_right _ _))).trans_le hbound,
    isOpen_iUnion hv, fun i => mem_iUnion.mpr ⟨i, hsV i⟩, ?_⟩
  intro t ht b hsub
  obtain ⟨i, hi⟩ := mem_iUnion.mp ht
  obtain ⟨n, hn⟩ := hh i t hi b
  have hl := hsub (mem_image_of_mem _ (mem_range_self n))
  apply hn
  rw [add_comm]
  exact ⟨hl.1, fun h => hl.2 (mem_iUnion.mpr ⟨i, h⟩)⟩

/-- Set formulation of the countable-slope witness, including the empty set. -/
theorem compact_avoids_countable_set_of_slopes {S : Set ℝ}
    (hS : S.Countable) (hS₀ : 0 ∉ S) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hzero : Tendsto a atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K U : Set ℝ, K ⊆ Icc (0 : ℝ) 1 ∧ IsCompact K ∧
      1 - ε ≤ volume K ∧ 0 < volume K ∧ IsOpen U ∧ S ⊆ U ∧
      ∀ t ∈ U, ∀ b : ℝ, ¬ (fun x => t*x+b) '' Set.range a ⊆ K := by
  letI : Countable S := hS.to_subtype
  have hs (s : S) : s.val ≠ 0 := fun h => hS₀ (h ▸ s.property)
  obtain ⟨K, U, hKI, hK, hmass, hpos, hU, hSU, havoid⟩ :=
    compact_avoids_countable_slopes ha hzero (fun s : S => s.val) hs hε
  exact ⟨K, U, hKI, hK, hmass, hpos, hU, fun t ht => hSU ⟨t, ht⟩, havoid⟩

/-- The open set of blocked slopes can always be chosen dense while still
containing every member of the prescribed countable set. -/
theorem compact_avoids_dense_open_slopes {S : Set ℝ}
    (hS : S.Countable) (hS₀ : 0 ∉ S) {a : ℕ → ℝ}
    (ha : ∀ n, 0 < a n) (hzero : Tendsto a atTop (𝓝 0))
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K U : Set ℝ, K ⊆ Icc (0 : ℝ) 1 ∧ IsCompact K ∧
      1 - ε ≤ volume K ∧ 0 < volume K ∧ IsOpen U ∧ Dense U ∧ S ⊆ U ∧
      ∀ t ∈ U, ∀ b : ℝ, ¬ (fun x => t*x+b) '' Set.range a ⊆ K := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ
  let D' := D \ {0}
  have hc : (S ∪ D').Countable := hS.union (hDc.mono sdiff_subset)
  have h0 : 0 ∉ S ∪ D' := by simp [D', hS₀]
  obtain ⟨K, U, hKI, hK, hmass, hpos, hU, hSU, havoid⟩ :=
    compact_avoids_countable_set_of_slopes hc h0 ha hzero hε
  exact ⟨K, U, hKI, hK, hmass, hpos, hU,
    (hDd.sdiff_singleton 0).mono (subset_union_right.trans hSU),
    subset_union_left.trans hSU, havoid⟩

end Erdos120Research

#print axioms Erdos120Research.unitArcWindows_cost
#print axioms Erdos120Research.compact_avoids_countable_slopes
#print axioms Erdos120Research.compact_avoids_countable_set_of_slopes
#print axioms Erdos120Research.compact_avoids_dense_open_slopes
