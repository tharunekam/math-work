module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
open MeasureTheory Set
open scoped ENNReal

namespace Erdos120.OctaveGluing

/-- All integer translates of a hole set. -/
def periodization (U : Set ℝ) : Set ℝ := ⋃ k : ℤ, (fun x : ℝ => x + (k : ℝ)) ⁻¹' U

theorem periodization_open {U : Set ℝ} (hU : IsOpen U) : IsOpen (periodization U) :=
  isOpen_iUnion fun _ => hU.preimage (continuous_id.add_const _)

theorem periodization_invariant (U : Set ℝ) {x : ℝ} (h : x ∈ periodization U) (z : ℤ) :
    x + (z : ℝ) ∈ periodization U := by
  obtain ⟨k, hk⟩ := mem_iUnion.mp h
  apply mem_iUnion.mpr
  refine ⟨k-z, ?_⟩
  change (x + (z : ℝ)) + ((k-z : ℤ) : ℝ) ∈ U
  simpa [Int.cast_sub, add_sub_cancel_right, add_sub_assoc, add_assoc, add_comm, add_left_comm] using hk

/-- Each period of the periodization has measure bounded by the unperiodized mass. -/
theorem periodization_cost {U : Set ℝ} (hU : MeasurableSet U) :
    volume (Icc 0 1 ∩ periodization U) ≤ volume U := by
  let cell (k : ℤ) : Set ℝ := Ico (k : ℝ) (k + 1) ∩ U
  have heq : volume (Icc 0 1 ∩ periodization U) = volume (Ico 0 1 ∩ periodization U) :=
    measure_congr (Ico_ae_eq_Icc.symm.inter (Filter.EventuallyEq.refl _ _))
  have hsub : Ico 0 1 ∩ periodization U ⊆ ⋃ k : ℤ, (fun x : ℝ => x + (k : ℝ)) ⁻¹' cell k := by
    rintro x ⟨⟨h0, h1⟩, hx⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨k, ⟨⟨by linarith, by linarith⟩, hk⟩⟩
  have hd : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
    intro i j hne
    apply disjoint_left.mpr
    intro x hi hj
    exact hne ((Int.floor_eq_iff.mpr hi.1).symm.trans (Int.floor_eq_iff.mpr hj.1))
  calc
    _ = _ := heq
    _ ≤ volume (⋃ k : ℤ, (fun x : ℝ => x + (k : ℝ)) ⁻¹' cell k) := measure_mono hsub
    _ ≤ ∑' k : ℤ, volume ((fun x : ℝ => x + (k : ℝ)) ⁻¹' cell k) := measure_iUnion_le _
    _ = ∑' k : ℤ, volume (cell k) := by simp [measure_preimage_add_right]
    _ = volume (⋃ k : ℤ, cell k) := (measure_iUnion hd (fun _ => measurableSet_Ico.inter hU)).symm
    _ ≤ volume U := measure_mono (iUnion_subset fun _ => inter_subset_right)

/-- Periodization extends a hit verified on one translation interval to every translate. -/
theorem periodize_hits {A U : Set ℝ}
    (hit : ∀ s ∈ Icc (1 : ℝ) 2, ∀ b ∈ Icc (0 : ℝ) 1, ∃ x ∈ A, s * x + b ∈ U) :
    ∀ s ∈ Icc (1 : ℝ) 2, ∀ b : ℝ, ∃ x ∈ A, s * x + b ∈ periodization U := by
  intro s hs b
  obtain ⟨x, hx, hh⟩ := hit s hs (Int.fract b) ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  refine ⟨x, hx, mem_iUnion.mpr ⟨-⌊b⌋, ?_⟩⟩
  change (s * x + b) + ((-⌊b⌋ : ℤ) : ℝ) ∈ U
  simpa [Int.fract, sub_eq_add_neg, add_assoc] using hh

end Erdos120.OctaveGluing

#print axioms Erdos120.OctaveGluing.periodization_cost
#print axioms Erdos120.OctaveGluing.periodize_hits
