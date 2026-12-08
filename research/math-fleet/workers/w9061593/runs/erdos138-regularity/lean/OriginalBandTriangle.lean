import Mathlib

open scoped BigOperators Pointwise
open Finset Classical

namespace E138Regularity.PhysicalProbeSampling

/-- The normalized overlap of two actual translates of the same finite window. -/
noncomputable def bandTriangle {K : Type*} [AddCommGroup K] [DecidableEq K]
    (I : Finset K) (z : K) : ℝ :=
  (∑ i ∈ I, if i-z ∈ I then (1:ℝ) else 0)/I.card

theorem band_triangle_range {K : Type*} [AddCommGroup K] [DecidableEq K]
    (I : Finset K) (hI : I.Nonempty) (z : K) :
    0 ≤ bandTriangle I z ∧ bandTriangle I z ≤ 1 := by
  classical
  have ip : 0 < (I.card:ℝ) := by exact_mod_cast card_pos.mpr hI
  constructor
  · exact div_nonneg (sum_nonneg (fun i _ => by split_ifs <;> norm_num)) ip.le
  · apply (div_le_iff₀ ip).mpr
    rw [one_mul]
    calc
      _ ≤ ∑ _i ∈ I, (1:ℝ) := sum_le_sum (fun i _ => by split_ifs <;> norm_num)
      _ = _ := by simp

theorem band_triangle_support {K : Type*} [AddCommGroup K] [DecidableEq K]
    (I : Finset K) {z : K} (positive : 0 < bandTriangle I z) : z ∈ I-I := by
  classical
  by_contra hz
  have none (i : K) (hi : i ∈ I) : i-z ∉ I := by
    intro h
    exact hz (mem_sub.mpr ⟨i,hi,i-z,h,by abel⟩)
  have all : (∑ i ∈ I, if i-z ∈ I then (1:ℝ) else 0)=0 :=
    sum_eq_zero (fun i hi => if_neg (none i hi))
  simp [bandTriangle,all] at positive

/-- For every scalar input and linear probe, uniform translation retains
exactly |I|/|K| of the original weight, including on a contamination set. -/
theorem band_triangle_translate_sum {K : Type*} [Fintype K] [AddCommGroup K]
    [DecidableEq K] (I : Finset K) (hI : I.Nonempty) (c : K) :
    (∑ b : K, bandTriangle I (c-b))=(I.card:ℝ) := by
  classical
  have ip : (I.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr hI).ne'
  have inner (i : K) : (∑ z : K, if i-z ∈ I then (1:ℝ) else 0)=(I.card:ℝ) := by
    calc
      _ = ∑ z : K, if z ∈ I then (1:ℝ) else 0 :=
        Equiv.sum_comp (Equiv.subLeft i) (fun z => if z ∈ I then (1:ℝ) else 0)
      _ = _ := by simp
  calc
    _ = ∑ b : K, bandTriangle I b := Equiv.sum_comp (Equiv.subLeft c) (bandTriangle I)
    _ = _ := by
      unfold bandTriangle
      rw [← sum_div,sum_comm]
      simp_rw [inner]
      simp [ip]

theorem exact_band_original_mass {K X : Type*} [Fintype K] [AddCommGroup K]
    [DecidableEq K] [Fintype X] (I : Finset K) (hI : I.Nonempty)
    (Y : X → ℝ) (v : X → K) :
    (∑ b : K, ∑ x : X, Y x*bandTriangle I (v x-b))=(∑ x, Y x)*I.card := by
  classical
  rw [sum_comm]
  simp_rw [←mul_sum,band_triangle_translate_sum I hI]
  rw [←sum_mul]

end E138Regularity.PhysicalProbeSampling
