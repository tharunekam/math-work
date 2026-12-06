import CutTransport
import IsolatedCapacity

namespace W160PairTransport

open scoped BigOperators
open W160RobustHalf

variable {V : Type*} [Fintype V]

/-- The available surplus equals the total variation of normalized capacities. -/
private theorem surplus_eq (v w : V → ℝ) (D : ℝ)
    (hvm : (∑ i, v i) = 1) (hwm : (∑ i, w i) = 1)
    (hdist : (∑ i, |v i - w i|) = 2 * D) :
    1 - (∑ i, min (v i) (w i)) = D := by
  have point (i : V) : |v i - w i| = v i + w i - 2 * min (v i) (w i) := by
    by_cases h : v i ≤ w i
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · have h' : w i ≤ v i := by linarith
      rw [min_eq_right h', abs_of_nonneg (sub_nonneg.mpr h')]
      ring
  simp_rw [point] at hdist
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hvm, hwm] at hdist
  linarith

/-- The W160 balanced-cut transport theorem, expressed using the usual
half-L1 total variation between the source and destination capacities. -/
theorem transport (R : V → V → Prop) [DecidableRel R] (v w t : V → ℝ) (D : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hvm : (∑ i, v i) = 1) (hwm : (∑ i, w i) = 1)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ v i) (htm : (∑ i, t i) = 1 / 2)
    (hdist : (∑ i, |v i - w i|) = 2 * D) :
    ∃ h : V → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧ (∑ i, h i) = 1 / 2 ∧
      energy R h + energy R (fun i => w i - h i) ≤
        energy R t + energy R (fun i => v i - t i) + D - D ^ 2 / 2 := by
  have cm : (∑ i, (v i - t i)) = 1 / 2 := by
    rw [Finset.sum_sub_distrib, hvm, htm]
    norm_num
  obtain ⟨h, hh, hm, hE⟩ := W160CutTransport.transport R w t (fun i => v i - t i)
    hw (fun i => (ht i).1) (fun i => sub_nonneg.mpr (ht i).2) hwm htm cm
  have cancel (i : V) : t i + (v i - t i) = v i := by ring
  simp_rw [cancel] at hE
  rw [surplus_eq v w D hvm hwm hdist] at hE
  exact ⟨h, hh, hm, hE⟩

/-- If every neighborhood in the new capacities has mass at most M, the
combined ordered energy increases by at most twice M times total variation. -/
theorem transport_with_neighbor_bound (R : V → V → Prop) [DecidableRel R] (symm : ∀ ⦃i j⦄, R i j → R j i)
    (v w t : V → ℝ) (D M : ℝ)
    (hw : ∀ i, 0 ≤ w i)
    (hvm : (∑ i, v i) = 1) (hwm : (∑ i, w i) = 1)
    (ht : ∀ i, 0 ≤ t i ∧ t i ≤ v i) (htm : (∑ i, t i) = 1 / 2)
    (hdist : (∑ i, |v i - w i|) = 2 * D)
    (neighbors : ∀ i, (∑ j, if R i j then w j else 0) ≤ M) :
    ∃ h : V → ℝ, (∀ i, 0 ≤ h i ∧ h i ≤ w i) ∧ (∑ i, h i) = 1 / 2 ∧
      energy R h + energy R (fun i => w i - h i) ≤
        energy R t + energy R (fun i => v i - t i) + 2 * M * D := by
  let c := fun i => min (v i) (w i)
  let f := fun i => min (t i) (c i)
  let g := fun i => c i - f i
  have cv (i : V) : c i ≤ v i := min_le_left _ _
  have cw (i : V) : c i ≤ w i := min_le_right _ _
  have f0 (i : V) : 0 ≤ f i := le_min (ht i).1 (le_min ((ht i).1.trans (ht i).2) (hw i))
  have ft (i : V) : f i ≤ t i := min_le_left _ _
  have g0 (i : V) : 0 ≤ g i := sub_nonneg.mpr (min_le_right _ _)
  have gt (i : V) : g i ≤ v i - t i := by
    dsimp only [g, f]
    by_cases he : t i ≤ c i
    · rw [min_eq_left he]
      linarith [cv i]
    · have he' : c i ≤ t i := by linarith
      rw [min_eq_right he']
      linarith [(ht i).2]

  let a := 1 / 2 - ∑ i, f i
  let b := 1 / 2 - ∑ i, g i
  have a0 : 0 ≤ a := sub_nonneg.mpr ((Finset.sum_le_sum fun i _ => ft i).trans htm.le)
  have b0 : 0 ≤ b := by
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset V)) => gt i)
    rw [Finset.sum_sub_distrib, hvm, htm] at h
    dsimp only [b]
    linarith
  have hD : 1 - (∑ i, c i) = D := surplus_eq v w D hvm hwm hdist
  have hab : a + b = D := by
    dsimp only [a, b, g]
    rw [Finset.sum_sub_distrib]
    linarith
  obtain ⟨k, hk0, hk1, hk⟩ : ∃ k : ℝ, 0 ≤ k ∧ k ≤ 1 ∧ k * D = a := by
    by_cases hz : D = 0
    · refine ⟨0, le_rfl, zero_le_one, ?_⟩
      linarith
    · have hp : 0 < D := by
        have hD0 : 0 ≤ D := by linarith
        exact lt_of_le_of_ne hD0 (Ne.symm hz)
      exact ⟨a / D, div_nonneg a0 hp.le, (div_le_one hp).mpr (by linarith),
        div_mul_cancel₀ a hz⟩

  let h := fun i => f i + k * (w i - c i)
  have hf (i : V) : f i ≤ h i :=
    le_add_of_nonneg_right (mul_nonneg hk0 (sub_nonneg.mpr (cw i)))
  have hg (i : V) : g i ≤ w i - h i := by
    have bound := mul_le_mul_of_nonneg_right hk1 (sub_nonneg.mpr (cw i))
    dsimp only [g, h]
    linarith
  have hm : (∑ i, h i) = 1 / 2 := by
    dsimp only [h]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hwm, hD, hk]
    dsimp only [a]
    ring
  have hm' : (∑ i, (w i - h i)) = 1 / 2 := by
    rw [Finset.sum_sub_distrib, hwm, hm]
    norm_num
  have h0 (i : V) : 0 ≤ h i := (f0 i).trans (hf i)
  have hcap (i : V) : h i ≤ w i := by linarith [g0 i, hg i]
  have ccap (i : V) : w i - h i ≤ w i := sub_le_self _ (h0 i)
  refine ⟨h, fun i => ⟨h0 i, hcap i⟩, hm, ?_⟩
  have oldF := energy_mono R f0 ft
  have oldG := energy_mono R g0 gt
  have newF := W160IsolatedCapacity.energy_increment R symm f h w M hf hcap neighbors
  have newG := W160IsolatedCapacity.energy_increment R symm g (fun i => w i - h i) w M
    hg ccap neighbors
  have fmass : (∑ i, f i) = 1 / 2 - a := by dsimp only [a]; ring
  have gmass : (∑ i, g i) = 1 / 2 - b := by dsimp only [b]; ring
  rw [hm, fmass] at newF
  rw [hm', gmass] at newG
  rw [← hab]
  nlinarith

end W160PairTransport

#print axioms W160PairTransport.transport
#print axioms W160PairTransport.transport_with_neighbor_bound
