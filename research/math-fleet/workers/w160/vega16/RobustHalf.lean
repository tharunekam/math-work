import Mathlib

/-! Stability of a weighted sparse half under a change of the vertex capacities. -/

namespace W160RobustHalf

open scoped BigOperators

variable {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]

noncomputable def energy (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0

theorem energy_mono {f g : V → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) : energy R f ≤ energy R g := by
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  by_cases hij : R i j
  · simp only [if_pos hij]
    exact mul_le_mul (hfg i) (hfg j) (hf j) ((hf i).trans (hfg i))
  · simp only [if_neg hij, le_refl]

/-- Adding mass between two nonnegative vectors costs at most the increase in
the ordered energy of the complete relation, including its diagonal. -/
theorem energy_increment {f g : V → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hfg : ∀ i, f i ≤ g i) :
    energy R g - energy R f ≤ (∑ i, g i)^2 - (∑ i, f i)^2 := by
  have hterm (i j : V) :
      (if R i j then g i * g j else 0) - (if R i j then f i * f j else 0)
        ≤ g i * g j - f i * f j := by
    by_cases hij : R i j
    · simp only [if_pos hij, le_refl]
    · simp only [if_neg hij, sub_self]
      exact sub_nonneg.mpr (mul_le_mul (hfg i) (hfg j) (hf j) ((hf i).trans (hfg i)))
  calc
    _ = ∑ i, ∑ j, ((if R i j then g i * g j else 0) -
        (if R i j then f i * f j else 0)) := by simp [energy, Finset.sum_sub_distrib]
    _ ≤ ∑ i, ∑ j, (g i * g j - f i * f j) :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
    _ = _ := by
      simp only [pow_two, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_comm

/-- Retain a feasible subweight f and fill the missing mass proportionally from
the unused capacity. This includes zero deficit. -/
theorem fill_half (w f : V → ℝ) (_hf : ∀ i, 0 ≤ f i) (hfw : ∀ i, f i ≤ w i)
    (hw : (∑ i, w i) = 1) (hm : (∑ i, f i) ≤ 1/2) :
    ∃ s : V → ℝ, (∀ i, f i ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 := by
  let m : ℝ := ∑ i, f i
  let a : ℝ := (1/2 - m) / (1 - m)
  have hm' : m ≤ 1/2 := hm
  have hd : 0 < 1 - m := by linarith
  have ha0 : 0 ≤ a := div_nonneg (by linarith) hd.le
  have ha1 : a ≤ 1 := (div_le_one hd).mpr (by linarith)
  refine ⟨fun i => f i + a * (w i - f i), ?_, ?_⟩
  · intro i
    have h0 := sub_nonneg.mpr (hfw i)
    have hu := mul_le_mul_of_nonneg_right ha1 h0
    constructor
    · exact le_add_of_nonneg_right (mul_nonneg ha0 h0)
    · linarith
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hw]
    change m + a * (1 - m) = 1/2
    dsimp only [a]
    field_simp [ne_of_gt hd]
    <;> ring

/-- The deficit counts only units of a reference selector which the new
capacities cannot keep. Its value is half minus the mass retained pointwise. -/
theorem of_deficit (w t : V → ℝ) (hw : ∀ i, 0 ≤ w i)
    (ht : ∀ i, 0 ≤ t i) (hwtotal : (∑ i, w i) = 1)
    (htotal : (∑ i, t i) = 1/2) (e δ : ℝ)
    (henergy : energy R t ≤ e)
    (hdef : 1/2 - (∑ i, min (t i) (w i)) ≤ δ) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1/2 ∧
      energy R s ≤ e + δ := by
  let f : V → ℝ := fun i => min (t i) (w i)
  have hf : ∀ i, 0 ≤ f i := fun i => le_min (ht i) (hw i)
  have hft : ∀ i, f i ≤ t i := fun i => min_le_left _ _
  have hfw : ∀ i, f i ≤ w i := fun i => min_le_right _ _
  have hm : (∑ i, f i) ≤ 1/2 := (Finset.sum_le_sum fun i _ => hft i).trans htotal.le
  obtain ⟨s, hs, hsum⟩ := fill_half w f hf hfw hwtotal hm
  refine ⟨s, fun i => ⟨(hf i).trans (hs i).1, (hs i).2⟩, hsum, ?_⟩
  have hg := energy_increment R hf (fun i => (hs i).1)
  rw [hsum] at hg
  have hbase := (energy_mono R hf hft).trans henergy
  change 1/2 - (∑ i, f i) ≤ δ at hdef
  nlinarith [sq_nonneg (1/2 - ∑ i, f i)]

end W160RobustHalf
