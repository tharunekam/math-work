import Interpolation

namespace W160SupportLift
open scoped BigOperators

variable {S T : Type*} [Fintype S] [Fintype T]

noncomputable def push (f : S → T) (w : S → ℝ) (j : T) : ℝ := by
  classical
  exact ∑ i, if j = f i then w i else 0

theorem regroup (f : S → T) (a : S → ℝ) (b : T → ℝ) :
    (∑ i, a i * b (f i)) = ∑ j, push f a j * b j := by
  classical
  calc
    _ = ∑ i, ∑ j, if j = f i then a i * b j else 0 := by simp
    _ = ∑ j, ∑ i, if j = f i then a i * b j else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      unfold push
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hit : j = f i <;> simp [hit]

private theorem kernel_regroup (f : S → T) (u : S → ℝ) (K : T → T → ℝ) :
    (∑ x, ∑ y, u x * (u y * K (f x) (f y))) =
      ∑ i, ∑ j, push f u i * (push f u j * K i j) := by
  calc
    _ = ∑ x, u x * (∑ j, push f u j * K (f x) j) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, regroup f u (K (f x))]
    _ = ∑ i, push f u i * (∑ j, push f u j * K i j) :=
      regroup f u (fun i => ∑ j, push f u j * K i j)
    _ = _ := by simp only [Finset.mul_sum]

theorem energy_push (f : S → T) (R : S → S → Prop) (H : T → T → Prop)
    [DecidableRel R] [DecidableRel H] (hom : ∀ i j, R i j → H (f i) (f j))
    (u : S → ℝ) (hu : ∀ i, 0 ≤ u i) :
    W160Interpolation.edge R u u ≤ W160Interpolation.edge H (push f u) (push f u) := by
  classical
  let K : T → T → ℝ := fun i j => if H i j then 1 else 0
  unfold W160Interpolation.edge
  calc
    _ ≤ ∑ x, ∑ y, u x * (u y * K (f x) (f y)) := by
      refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
      by_cases hr : R x y
      · simp [hr, K, hom x y hr]
      · by_cases hh : H (f x) (f y)
        · simpa [hr, K, hh] using mul_nonneg (hu x) (hu y)
        · simp [hr, K, hh]
    _ = ∑ i, ∑ j, push f u i * (push f u j * K i j) := kernel_regroup f u K
    _ = _ := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases h : H i j <;> simp [K, h]

theorem lift_half (f : S → T) (R : S → S → Prop) (H : T → T → Prop)
    [DecidableRel R] [DecidableRel H] (hom : ∀ i j, R i j → H (f i) (f j))
    (w : S → ℝ) (hw : ∀ i, 0 ≤ w i) (t : T → ℝ)
    (ht : ∀ j, 0 ≤ t j ∧ t j ≤ push f w j)
    (mass : (∑ j, t j) = 1 / 2) (energy : W160Interpolation.edge H t t ≤ 1 / 25) :
    ∃ s : S → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1 / 2 ∧
      W160Interpolation.edge R s s ≤ 1 / 25 := by
  classical
  let ratio : T → ℝ := fun j => if push f w j = 0 then 0 else t j / push f w j
  have upper (j : T) : 0 ≤ push f w j := le_trans (ht j).1 (ht j).2
  have factor (j : T) : push f w j * ratio j = t j := by
    by_cases hz : push f w j = 0
    · have zero : t j = 0 := le_antisymm (by simpa [hz] using (ht j).2) (ht j).1
      simp [ratio, hz, zero]
    · simp only [ratio, if_neg hz]
      field_simp
  have low (j : T) : 0 ≤ ratio j := by
    by_cases hz : push f w j = 0
    · simp [ratio, hz]
    · simpa only [ratio, if_neg hz] using div_nonneg (ht j).1 (upper j)
  have bound (j : T) : ratio j ≤ 1 := by
    by_cases hz : push f w j = 0
    · simp [ratio, hz]
    · have hp : 0 < push f w j := lt_of_le_of_ne (upper j) (Ne.symm hz)
      by_contra! bad
      have bigger := mul_lt_mul_of_pos_left bad hp
      rw [mul_one, factor j] at bigger
      exact (not_lt_of_ge (ht j).2) bigger
  let s : S → ℝ := fun i => w i * ratio (f i)
  have bounds (i : S) : 0 ≤ s i ∧ s i ≤ w i :=
    ⟨mul_nonneg (hw i) (low (f i)), (mul_le_mul_of_nonneg_left (bound (f i)) (hw i)).trans_eq (mul_one _)⟩
  have projected : push f s = t := by
    funext j
    calc
      _ = push f w j * ratio j := by
        unfold push
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        by_cases hit : j = f i <;> simp [s, hit]
      _ = t j := factor j
  refine ⟨s, bounds, ?_, ?_⟩
  · have hs := regroup f s (fun _ => 1)
    simpa only [mul_one, projected, mass] using hs
  · have he := energy_push f R H hom s (fun i => (bounds i).1)
    rw [projected] at he
    exact he.trans energy

end W160SupportLift
