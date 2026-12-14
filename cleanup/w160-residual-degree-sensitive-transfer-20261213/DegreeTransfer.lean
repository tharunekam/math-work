import RobustHalf

/-! Degree-sensitive mass transfer. The source-spread estimate takes the
quadratic bounds on removed/added masses explicitly, so it is usable with a
separate weighted Mantel lemma. -/
namespace W160DegreeTransfer
open scoped BigOperators

variable {V : Type*} [Fintype V] (R : V → V → Prop) [DecidableRel R]

noncomputable def B (a b : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then a i * b j else 0

noncomputable def degree (t : V → ℝ) (i : V) : ℝ :=
  ∑ j, if R i j then t j else 0

theorem B_comm (symm : ∀ i j, R i j ↔ R j i) (a b : V → ℝ) :
    B R a b = B R b a := by
  unfold B
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : R i j
  · rw [if_pos ((symm i j).mp h), if_pos h, mul_comm]
  · rw [if_neg (fun h' => h ((symm i j).mpr h')), if_neg h]

theorem B_add_left (a b c : V → ℝ) :
    B R (fun i => a i + b i) c = B R a c + B R b c := by
  unfold B
  have h (i j : V) :
      (if R i j then (a i + b i) * c j else 0) =
      (if R i j then a i * c j else 0) +
      (if R i j then b i * c j else 0) := by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_add_distrib]

theorem B_sub_left (a b c : V → ℝ) :
    B R (fun i => a i - b i) c = B R a c - B R b c := by
  unfold B
  have h (i j : V) :
      (if R i j then (a i - b i) * c j else 0) =
      (if R i j then a i * c j else 0) -
      (if R i j then b i * c j else 0) := by
    split_ifs <;> ring
  simp_rw [h, Finset.sum_sub_distrib]

theorem B_add_right (symm : ∀ i j, R i j ↔ R j i) (a b c : V → ℝ) :
    B R a (fun i => b i + c i) = B R a b + B R a c := by
  rw [B_comm R symm a, B_add_left, B_comm R symm b a, B_comm R symm c a]

theorem B_sub_right (symm : ∀ i j, R i j ↔ R j i) (a b c : V → ℝ) :
    B R a (fun i => b i - c i) = B R a b - B R a c := by
  rw [B_comm R symm a, B_sub_left, B_comm R symm b a, B_comm R symm c a]

theorem B_degree (a t : V → ℝ) :
    B R a t = ∑ i, a i * degree R t i := by
  unfold B degree
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  split_ifs <;> ring

theorem B_nonneg (a b : V → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hb : ∀ i, 0 ≤ b i) : 0 ≤ B R a b := by
  unfold B
  apply Finset.sum_nonneg
  intro i _
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact mul_nonneg (ha i) (hb j)
  · exact le_rfl

theorem degree_mono {a b : V → ℝ} (hab : ∀ i, a i ≤ b i) (i : V) :
    degree R a i ≤ degree R b i := by
  unfold degree
  apply Finset.sum_le_sum
  intro j _
  split_ifs
  · exact hab j
  · exact le_rfl

theorem B_upper (a t : V → ℝ) (D : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hD : ∀ i, degree R t i ≤ D) : B R a t ≤ (∑ i, a i) * D := by
  rw [B_degree, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hD i) (ha i)

theorem B_lower (a t : V → ℝ) (L : ℝ) (ha : ∀ i, 0 ≤ a i)
    (hL : ∀ i, 0 < a i → L ≤ degree R t i) :
    (∑ i, a i) * L ≤ B R a t := by
  rw [B_degree, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  by_cases hp : 0 < a i
  · exact mul_le_mul_of_nonneg_left (hL i hp) (ha i)
  · have hz : a i = 0 := le_antisymm (le_of_not_gt hp) (ha i)
    simp [hz]

/-- Filling inside new capacities costs at most twice the maximum weighted
neighborhood mass times the amount added. -/
theorem increment_of_degree (symm : ∀ i j, R i j ↔ R j i)
    (f g w : V → ℝ) (D : ℝ) (hfg : ∀ i, f i ≤ g i)
    (hgw : ∀ i, g i ≤ w i) (hD : ∀ i, degree R w i ≤ D) :
    W160RobustHalf.energy R g - W160RobustHalf.energy R f ≤
      2 * D * ((∑ i, g i) - ∑ i, f i) := by
  let a : V → ℝ := fun i => g i - f i
  have ha : ∀ i, 0 ≤ a i := fun i => sub_nonneg.mpr (hfg i)
  have hfD : ∀ i, degree R f i ≤ D :=
    fun i => (degree_mono R (fun j => (hfg j).trans (hgw j)) i).trans (hD i)
  have hgD : ∀ i, degree R g i ≤ D :=
    fun i => (degree_mono R hgw i).trans (hD i)
  have hf := B_upper R a f D ha hfD
  have hg := B_upper R a g D ha hgD
  have hsum : (∑ i, a i) = (∑ i, g i) - ∑ i, f i := by
    simp only [a, Finset.sum_sub_distrib]
  have hsplit : B R g g - B R f f = B R a g + B R a f := by
    dsimp only [a]
    rw [B_sub_left, B_sub_left, B_comm R symm g f]
    ring
  change B R g g - B R f f ≤ _
  rw [hsplit]
  rw [hsum] at hf hg
  nlinarith only [hf, hg]

/-- A degree-sensitive version of the existing pointwise-retention lemma. -/
theorem of_deficit_degree (symm : ∀ i j, R i j ↔ R j i)
    (w t : V → ℝ) (D : ℝ) (hw : ∀ i, 0 ≤ w i) (ht : ∀ i, 0 ≤ t i)
    (hn : (∑ i, w i) = 1) (hm : (∑ i, t i) = 1/2)
    (hD : ∀ i, degree R w i ≤ D) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      W160RobustHalf.energy R s ≤ W160RobustHalf.energy R t +
        2 * D * (1/2 - ∑ i, min (t i) (w i)) := by
  let f : V → ℝ := fun i => min (t i) (w i)
  have hf : ∀ i, 0 ≤ f i := fun i => le_min (ht i) (hw i)
  have hft : ∀ i, f i ≤ t i := fun i => min_le_left _ _
  have hfw : ∀ i, f i ≤ w i := fun i => min_le_right _ _
  have hmf : (∑ i, f i) ≤ 1/2 :=
    (Finset.sum_le_sum fun i _ => hft i).trans hm.le
  obtain ⟨s, hs, hsum⟩ := W160RobustHalf.fill_half w f hf hfw hn hmf
  refine ⟨s, fun i => ⟨(hf i).trans (hs i).1, (hs i).2⟩, hsum, ?_⟩
  have he := increment_of_degree R symm f s w D (fun i => (hs i).1)
    (fun i => (hs i).2) hD
  rw [hsum] at he
  have hbase := W160RobustHalf.energy_mono R hf hft
  change W160RobustHalf.energy R s ≤ W160RobustHalf.energy R t +
    2 * D * (1/2 - ∑ i, f i)
  linarith only [he, hbase]

/-- A sharper bound depending on degrees in the reference half. The two
quadratic hypotheses follow from triangle-freeness by weighted Mantel. -/
theorem reference_spread (symm : ∀ i j, R i j ↔ R j i)
    (t a b : V → ℝ) (M L d : ℝ)
    (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hma : (∑ i, a i) = d) (hmb : (∑ i, b i) = d)
    (hM : ∀ i, degree R t i ≤ M) (hL : ∀ i, 0 < a i → L ≤ degree R t i)
    (hqa : B R a a ≤ d^2/2) (hqb : B R b b ≤ d^2/2) :
    B R (fun i => t i - a i + b i) (fun i => t i - a i + b i) ≤
      B R t t + 2 * (M - L) * d + d^2 := by
  have h1 := B_upper R b t M hb hM
  have h2 := B_lower R a t L ha hL
  rw [hmb] at h1
  rw [hma] at h2
  have hc := B_nonneg R a b ha hb
  simp only [B_add_left, B_sub_left, B_add_right R symm, B_sub_right R symm]
  have e1 := B_comm R symm t a
  have e2 := B_comm R symm t b
  have e3 := B_comm R symm b a
  nlinarith only [h1, h2, hqa, hqb, hc, e1, e2, e3]

/-- The two scalar radii follow from the corresponding transfer estimates. -/
theorem pair_degree_radius (e₁ e₂ d₁ d₂ : ℝ)
    (hE : e₁ + e₂ ≤ 1943/25600) (hD : d₁ + d₂ ≤ 21/4096) :
    e₁ + (4/5)*d₁ + (e₂ + (4/5)*d₂) ≤ 2/25 := by
  linarith only [hE, hD]

theorem bottleneck_reference_radius :
    (7772 : ℝ) / 320^2 + (127/320)*(5/487) + (5/487)^2/4 < 2/25 := by
  norm_num

end W160DegreeTransfer
