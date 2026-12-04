import W34PackingDeficits
import W34PackingNumerics

/-!
# Block vectors and the centered label direction

The vector of a block is its positive indicator minus its negative indicator.
The exact deficit identities determine its mean and diagonal Gram entries.
The original distinct natural labels give a nonzero centered direction on which
every block has the same dot product.
-/

open scoped BigOperators

namespace W34PackingVectors

open W34MixedTriples W34PackingFamily W34PackingDeficits

noncomputable def blockVector (B : Block) (i : ℕ) : ℝ :=
  (if i ∈ B.1 then 1 else 0) - (if i ∈ B.2 then 1 else 0)

noncomputable def meanLabel (A : Finset ℕ) : ℝ :=
  (∑ i ∈ A, (i : ℝ)) / (A.card : ℝ)

noncomputable def centeredLabel (A : Finset ℕ) (i : ℕ) : ℝ :=
  (i : ℝ) - meanLabel A

theorem sum_conditional_real
    {α : Type*} (F : Finset α) (p : α → Prop) [DecidablePred p] (k : ℝ) :
    (∑ a ∈ F, if p a then k else 0) = ((F.filter p).card : ℝ) * k := by
  calc
    _ = ∑ _a ∈ F.filter p, k := by rw [Finset.sum_filter]
    _ = _ := by simp

theorem sum_indicator_mul
    {A P : Finset ℕ} (hP : P ⊆ A) (f : ℕ → ℝ) :
    (∑ i ∈ A, (if i ∈ P then (1 : ℝ) else 0) * f i) =
      ∑ i ∈ P, f i := by
  have hFilter : A.filter (fun i => i ∈ P) = P := by
    ext i
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hP h, h⟩⟩
  calc
    _ = ∑ i ∈ A, if i ∈ P then f i else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      by_cases h : i ∈ P <;> simp [h]
    _ = _ := by rw [← Finset.sum_filter, hFilter]

theorem blockVector_sq {B : Block} (hdis : Disjoint B.1 B.2) (i : ℕ) :
    blockVector B i ^ 2 = if i ∈ B.1 ∪ B.2 then 1 else 0 := by
  by_cases hp : i ∈ B.1 <;> by_cases hn : i ∈ B.2
  · exact (Finset.disjoint_left.mp hdis hp hn).elim
  · simp [blockVector, hp, hn]
  · simp [blockVector, hp, hn]
  · simp [blockVector, hp, hn]

theorem sum_blockVector (F : Finset Block) (i : ℕ) :
    (∑ B ∈ F, blockVector B i) =
      ((F.filter (fun B => i ∈ B.1)).card : ℝ) -
        ((F.filter (fun B => i ∈ B.2)).card : ℝ) := by
  simp only [blockVector, Finset.sum_sub_distrib, sum_conditional_real, mul_one]

theorem sum_blockVector_sq
    {A : Finset ℕ} {t : ℤ} {F : Finset Block}
    (hF : F ⊆ properBlocks A t) (i : ℕ) :
    (∑ B ∈ F, blockVector B i ^ 2) =
      ((F.filter (fun B => i ∈ B.1 ∪ B.2)).card : ℝ) := by
  calc
    _ = ∑ B ∈ F, if i ∈ B.1 ∪ B.2 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro B hB
      rcases mem_properBlocks.mp (hF hB) with ⟨_, _, _, _, hdis, _⟩
      exact blockVector_sq hdis i
    _ = _ := by rw [sum_conditional_real, mul_one]

theorem blockVector_mul (B : Block) (i j : ℕ) :
    blockVector B i * blockVector B j =
      (if i ∈ B.1 ∧ j ∈ B.1 then 1 else 0) +
      (if i ∈ B.2 ∧ j ∈ B.2 then 1 else 0) -
      (if i ∈ B.1 ∧ j ∈ B.2 then 1 else 0) -
      (if i ∈ B.2 ∧ j ∈ B.1 then 1 else 0) := by
  by_cases hip : i ∈ B.1 <;> by_cases hin : i ∈ B.2 <;>
    by_cases hjp : j ∈ B.1 <;> by_cases hjn : j ∈ B.2 <;>
    simp [blockVector, hip, hin, hjp, hjn]

theorem sum_blockVector_mul (F : Finset Block) (i j : ℕ) :
    (∑ B ∈ F, blockVector B i * blockVector B j) =
      ((F.filter (fun B => i ∈ B.1 ∧ j ∈ B.1)).card : ℝ) +
      ((F.filter (fun B => i ∈ B.2 ∧ j ∈ B.2)).card : ℝ) -
      ((F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)).card : ℝ) -
      ((F.filter (fun B => i ∈ B.2 ∧ j ∈ B.1)).card : ℝ) := by
  simp_rw [blockVector_mul]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
    sum_conditional_real, mul_one]

theorem mean_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i : ℕ} (hi : i ∈ A) :
    9 * (∑ B ∈ F, blockVector B i) =
      (negativeDeficit A F i : ℝ) - (positiveDeficit A F i : ℝ) := by
  have hp : 2 * (positiveDeficit A F i : ℝ) +
      18 * ((F.filter (fun B => i ∈ B.1)).card : ℝ) =
        ((3 * (A.card - 1) * (A.card - 2) : ℕ) : ℝ) := by
    exact_mod_cast positive_deficit_identity hB3 hF hi
  have hn : 2 * (negativeDeficit A F i : ℝ) +
      18 * ((F.filter (fun B => i ∈ B.2)).card : ℝ) =
        ((3 * (A.card - 1) * (A.card - 2) : ℕ) : ℝ) := by
    exact_mod_cast negative_deficit_identity hB3 hF hi
  rw [sum_blockVector]
  linarith

theorem mean_abs_le_degree
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    {i : ℕ} (hi : i ∈ A) :
    |∑ B ∈ F, blockVector B i| ≤ (uncoveredDegree A F i : ℝ) / 9 := by
  apply W34PackingNumerics.mean_error_from_deficits
    (uncoveredDegree A F i : ℝ)
    (positiveDeficit A F i : ℝ) (negativeDeficit A F i : ℝ)
    (∑ B ∈ F, blockVector B i)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · exact_mod_cast (uncoveredDegree_eq_add A F i).symm
  · exact mean_deficit_identity hB3 hF hi

theorem diagonal_deficit_identity
    {A : Finset ℕ} {t : ℤ} (hB3 : W34Signed.IsB3 A)
    {F : Finset Block} (hF : F ⊆ properBlocks A t)
    (hsize : 2 ≤ A.card) {i : ℕ} (hi : i ∈ A) :
    (∑ B ∈ F, blockVector B i * blockVector B i) =
      ((A.card : ℝ) - 1) * ((A.card : ℝ) - 2) / 3 -
        (uncoveredDegree A F i : ℝ) / 9 := by
  have h1 : 1 ≤ A.card := by omega
  have hc : (uncoveredDegree A F i : ℝ) +
      9 * ((F.filter (fun B => i ∈ B.1 ∪ B.2)).card : ℝ) =
        3 * ((A.card - 1 : ℕ) : ℝ) * ((A.card - 2 : ℕ) : ℝ) := by
    exact_mod_cast coordinate_deficit_identity hB3 hF hi
  rw [Nat.cast_sub h1, Nat.cast_sub hsize] at hc
  norm_num only at hc
  have hs := sum_blockVector_sq hF i
  simp only [pow_two] at hs
  rw [hs]
  linarith

theorem blockVector_sum
    {A : Finset ℕ} {t : ℤ} {B : Block} (hB : B ∈ properBlocks A t) :
    (∑ i ∈ A, blockVector B i) = 0 := by
  rcases mem_properBlocks.mp hB with ⟨hP, hQ, hcP, hcQ, _, _⟩
  have hp := sum_indicator_mul hP (fun _ => (1 : ℝ))
  have hn := sum_indicator_mul hQ (fun _ => (1 : ℝ))
  simp only [mul_one] at hp hn
  simp only [blockVector, Finset.sum_sub_distrib]
  rw [hp, hn]
  simp [hcP, hcQ]

theorem blockVector_label_dot
    {A : Finset ℕ} {t : ℤ} {B : Block} (hB : B ∈ properBlocks A t) :
    (∑ i ∈ A, blockVector B i * (i : ℝ)) = (t : ℝ) := by
  rcases mem_properBlocks.mp hB with ⟨hP, hQ, _, _, _, hsum⟩
  have hp := sum_indicator_mul hP (fun i => (i : ℝ))
  have hn := sum_indicator_mul hQ (fun i => (i : ℝ))
  simp only [blockVector, sub_mul, Finset.sum_sub_distrib]
  rw [hp, hn]
  have hs : ((B.1.sum id : ℕ) : ℝ) - ((B.2.sum id : ℕ) : ℝ) = (t : ℝ) := by
    exact_mod_cast hsum
  simpa only [Nat.cast_sum, id_eq] using hs

theorem centeredLabel_sum {A : Finset ℕ} (hA : 0 < A.card) :
    (∑ i ∈ A, centeredLabel A i) = 0 := by
  have hcard : (A.card : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hA)
  simp only [centeredLabel, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, nsmul_eq_mul]
  dsimp only [meanLabel]
  field_simp [hcard]
  ring

theorem centeredLabel_sum_sq_pos {A : Finset ℕ} (hA : 2 ≤ A.card) :
    0 < ∑ i ∈ A, centeredLabel A i ^ 2 := by
  by_contra hnot
  have hsum0 : (∑ i ∈ A, centeredLabel A i ^ 2) = 0 := by
    have hnonneg := Finset.sum_nonneg (fun i (_ : i ∈ A) => sq_nonneg (centeredLabel A i))
    linarith
  have hzero : ∀ i ∈ A, centeredLabel A i = 0 := by
    intro i hi
    have hle := Finset.single_le_sum (fun j (_ : j ∈ A) =>
      sq_nonneg (centeredLabel A j)) hi
    rw [hsum0] at hle
    nlinarith [sq_nonneg (centeredLabel A i)]
  have hcard : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have hi0 := hzero i hi
    have hj0 := hzero j hj
    dsimp only [centeredLabel] at hi0 hj0
    have heq : (i : ℝ) = (j : ℝ) := by linarith
    exact_mod_cast heq
  omega

theorem blockVector_centered_dot
    {A : Finset ℕ} {t : ℤ} {B : Block} (hB : B ∈ properBlocks A t) :
    (∑ i ∈ A, blockVector B i * centeredLabel A i) = (t : ℝ) := by
  simp only [centeredLabel, mul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_mul, blockVector_sum hB, blockVector_label_dot hB]
  ring

end W34PackingVectors
