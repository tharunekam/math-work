import Mathlib

namespace MathFleetVegaMasks

noncomputable def choose {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (I : Finset V) (j : V) (z : V) : ℝ :=
  if z ∈ I then w z else if z = j then 1 / 2 - ∑ x ∈ I, w x else 0

theorem complement_mass {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hsum : (∑ z, w z) = 1)
    (I : Finset V) (j : V) (hj : j ∉ I) :
    (∑ z ∈ (insert j I)ᶜ, w z) = 1 - w j - ∑ z ∈ I, w z := by
  have h := Finset.sum_compl_add_sum (insert j I) w
  rw [Finset.sum_insert hj, hsum] at h
  linarith

theorem complement_feasible {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hsum : (∑ z, w z) = 1)
    (I : Finset V) (j : V) (hj : j ∉ I)
    (hI : (∑ z ∈ I, w z) ≤ 1 / 2)
    (hc : 1 / 2 - (∑ z ∈ I, w z) ≤ w j) :
    j ∉ (insert j I)ᶜ ∧
      (∑ z ∈ (insert j I)ᶜ, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ (insert j I)ᶜ, w z) ≤ w j := by
  have hm := complement_mass w hsum I j hj
  refine ⟨by simp, ?_, ?_⟩
  · rw [hm]
    linarith
  · rw [hm]
    linarith

theorem choose_complement {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hsum : (∑ z, w z) = 1)
    (I : Finset V) (j : V) (hj : j ∉ I) :
    choose w (insert j I)ᶜ j = fun z => w z - choose w I j z := by
  have hm := complement_mass w hsum I j hj
  funext z
  by_cases hz : z ∈ I
  · have hzj : z ≠ j := by
      intro he
      subst z
      exact hj hz
    simp [choose, hz, hzj]
  · by_cases hzj : z = j
    · subst z
      have hjc : j ∉ (insert j I)ᶜ := by simp
      simp only [choose, if_neg hjc, if_neg hj, if_pos rfl]
      rw [hm]
      ring
    · simp [choose, hz, hzj]

theorem sparse_mask_of_pair {V : Type*} [Fintype V] [DecidableEq V]
    (w : V → ℝ) (hsum : (∑ z, w z) = 1)
    (Q : (V → ℝ) → ℝ)
    (I : Finset V) (j : V) (hj : j ∉ I)
    (hI : (∑ z ∈ I, w z) ≤ 1 / 2)
    (hc : 1 / 2 - (∑ z ∈ I, w z) ≤ w j)
    (hp : 25 * (Q (choose w I j) + Q (fun z => w z - choose w I j z)) ≤ 2) :
    ∃ (J : Finset V) (k : V), k ∉ J ∧
      (∑ z ∈ J, w z) ≤ 1 / 2 ∧
      1 / 2 - (∑ z ∈ J, w z) ≤ w k ∧
      25 * Q (choose w J k) ≤ 1 := by
  by_cases hg : 25 * Q (choose w I j) ≤ 1
  · exact ⟨I, j, hj, hI, hc, hg⟩
  · obtain ⟨hJj, hJ, hJc⟩ := complement_feasible w hsum I j hj hI hc
    refine ⟨(insert j I)ᶜ, j, hJj, hJ, hJc, ?_⟩
    rw [choose_complement w hsum I j hj]
    linarith [not_le.mp hg]

end MathFleetVegaMasks
