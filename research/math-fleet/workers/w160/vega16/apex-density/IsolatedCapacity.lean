import RobustHalf

namespace W160IsolatedCapacity

open scoped BigOperators
open W160RobustHalf

variable {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]

private noncomputable def mixed (f g : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then f i * g j else 0

private theorem mixed_comm (symm : ∀ ⦃i j⦄, R i j → R j i) (f g : V → ℝ) :
    mixed R f g = mixed R g f := by
  unfold mixed
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : R i j
  · have h' : R j i := symm h
    simp [h, h', mul_comm]
  · have h' : ¬ R j i := fun x => h (symm x)
    simp [h, h']

private theorem mixed_bound (u v w : V → ℝ) (M : ℝ)
    (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, v i ≤ w i)
    (rows : ∀ i, (∑ j, if R i j then w j else 0) ≤ M) :
    mixed R u v ≤ (∑ i, u i) * M := by
  unfold mixed
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  calc
    (∑ j, if R i j then u i * v j else 0)
        = u i * (∑ j, if R i j then v j else 0) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          by_cases h : R i j <;> simp [h]
    _ ≤ u i * M := by
      apply mul_le_mul_of_nonneg_left _ (hu i)
      apply le_trans _ (rows i)
      apply Finset.sum_le_sum
      intro j _
      by_cases h : R i j
      · simpa [h] using hv j
      · simp [h]

/-- Increasing a selector inside fixed vertex capacities costs at most twice
the common upper bound on neighborhood mass times the mass added. -/
theorem energy_increment (symm : ∀ ⦃i j⦄, R i j → R j i) (f g w : V → ℝ) (M : ℝ)
    (hfg : ∀ i, f i ≤ g i) (hgw : ∀ i, g i ≤ w i)
    (rows : ∀ i, (∑ j, if R i j then w j else 0) ≤ M) :
    energy R g - energy R f ≤ 2 * M * ((∑ i, g i) - ∑ i, f i) := by
  let u := fun i => g i - f i
  have hu : ∀ i, 0 ≤ u i := fun i => sub_nonneg.mpr (hfg i)
  have hfw : ∀ i, f i ≤ w i := fun i => (hfg i).trans (hgw i)
  have expansion : energy R g - energy R f = mixed R u g + mixed R f u := by
    unfold energy mixed
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : R i j <;> simp [h, u] <;> ring
  rw [expansion, mixed_comm R symm f u]
  have first := mixed_bound R u g w M hu hgw rows
  have second := mixed_bound R u f w M hu hfw rows
  have hm : (∑ i, u i) = (∑ i, g i) - ∑ i, f i := by
    dsimp only [u]
    rw [Finset.sum_sub_distrib]
  rw [hm] at first second
  linarith

/-- On the retained graph, select the mass needed after all independent
isolated capacity a is used and capacity d is discarded. -/
theorem exists_prescribed_mass (symm : ∀ ⦃i j⦄, R i j → R j i) (w f : V → ℝ) (a b d : ℝ)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (normal : a + b + d = 1)
    (balance : 2 * d ≤ 3 * a) (room : 1 / 2 ≤ a + b) (small : a ≤ 1 / 2)
    (hw : ∀ i, 0 ≤ w i) (hwm : (∑ i, w i) = b)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ w i) (hfm : (∑ i, f i) = b / 2)
    (henergy : energy R f ≤ b ^ 2 / 25)
    (rows : ∀ i, (∑ j, if R i j then w j else 0) ≤ 2 * b / 5) :
    ∃ g : V → ℝ, (∀ i, 0 ≤ g i ∧ g i ≤ w i) ∧
      (∑ i, g i) = 1 / 2 - a ∧ energy R g ≤ 1 / 25 := by
  have hb : 0 ≤ b := by
    rw [← hwm]
    exact Finset.sum_nonneg (fun i _ => hw i)
  have hb1 : b ≤ 1 := by linarith
  by_cases zero : b = 0
  · have ha' : 1 / 2 - a = 0 := by linarith
    refine ⟨fun _ => 0, fun i => ⟨le_rfl, hw i⟩, ?_, ?_⟩
    · simp [ha']
    · norm_num [energy]
  have hpos : 0 < b := lt_of_le_of_ne hb (Ne.symm zero)
  have hp : 0 < b / 2 := by linarith
  let t : ℝ := 1 / 2 - a
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have htb : t ≤ b := by dsimp [t]; linarith
  by_cases low : t ≤ b / 2
  · let k := t / (b / 2)
    have hk0 : 0 ≤ k := div_nonneg ht hp.le
    have hk1 : k ≤ 1 := (div_le_one hp).mpr low
    have hk : k * (b / 2) = t := div_mul_cancel₀ t hp.ne'
    have hgf : ∀ i, k * f i ≤ f i := fun i => by
      simpa using mul_le_mul_of_nonneg_right hk1 (hf i).1
    have hg : ∀ i, 0 ≤ k * f i := fun i => mul_nonneg hk0 (hf i).1
    refine ⟨fun i => k * f i, fun i => ⟨hg i, (hgf i).trans (hf i).2⟩, ?_, ?_⟩
    · rw [← Finset.mul_sum, hfm]
      exact hk
    · have hE := W160RobustHalf.energy_mono R hg hgf
      nlinarith [mul_nonneg (sub_nonneg.mpr hb1) (show 0 ≤ 1 + b by linarith)]
  · let k := (t - b / 2) / (b / 2)
    have hk0 : 0 ≤ k := div_nonneg (by linarith) hp.le
    have hk1 : k ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hk : k * (b / 2) = t - b / 2 := div_mul_cancel₀ _ hp.ne'
    let g := fun i => f i + k * (w i - f i)
    have hfg : ∀ i, f i ≤ g i := fun i =>
      le_add_of_nonneg_right (mul_nonneg hk0 (sub_nonneg.mpr (hf i).2))
    have hgw : ∀ i, g i ≤ w i := by
      intro i
      have h := mul_le_mul_of_nonneg_right hk1 (sub_nonneg.mpr (hf i).2)
      dsimp [g]
      linarith
    have hgm : (∑ i, g i) = t := by
      dsimp only [g]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hwm, hfm]
      rw [show b - b / 2 = b / 2 by ring, hk]
      ring
    refine ⟨g, fun i => ⟨(hf i).1.trans (hfg i), hgw i⟩, hgm, ?_⟩
    have inc := energy_increment R symm f g w (2 * b / 5) hfg hgw rows
    rw [hgm, hfm, show t - b / 2 = (d - a) / 2 by dsimp [t]; linarith] at inc
    have gap : 5 * (d - a) ≤ 1 - b := by linarith
    nlinarith [mul_le_mul_of_nonneg_left gap hb, sq_nonneg (1 - b)]

end W160IsolatedCapacity

#print axioms W160IsolatedCapacity.energy_increment
#print axioms W160IsolatedCapacity.exists_prescribed_mass
