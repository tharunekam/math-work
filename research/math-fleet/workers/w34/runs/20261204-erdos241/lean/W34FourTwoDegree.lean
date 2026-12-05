import W34FourTwoComplement
import W34PackingVectors

/-!
# The signed incidence Gram row

The diagonal is the vertex degree. Opposite and equal roles bound the absolute
value of every other entry. A zero signed sum therefore controls the degree
times the absolute value of the vertex label.
-/

open scoped BigOperators

namespace W34FourTwoDegree

open W34Signed W34FourTwoFamily W34FourTwoMatch W34FourTwoComplement W34PackingVectors
open W34PackingFamily (Block)

noncomputable def gram (A : Finset ℕ) (t : ℤ) (i j : ℕ) : ℝ :=
  ∑ B ∈ blocks A t, blockVector B i * blockVector B j

def degree (A : Finset ℕ) (t : ℤ) (i : ℕ) : ℕ :=
  ((blocks A t).filter (fun B => i ∈ B.1 ∪ B.2)).card

theorem gram_diag (A : Finset ℕ) (t : ℤ) (i : ℕ) :
    gram A t i i = (degree A t i : ℝ) := by
  calc
    _ = ∑ B ∈ blocks A t, (if i ∈ B.1 ∪ B.2 then (1 : ℝ) else 0) := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [← pow_two]
      exact blockVector_sq (mem_blocks.mp hB).2.2.2.2.1 i
    _ = _ := by rw [sum_conditional_real, mul_one]; rfl

theorem gram_eq_roles (A : Finset ℕ) (t : ℤ) (i j : ℕ) :
    gram A t i j = ((through A t {i,j} ∅).card : ℝ) +
      ((through A t ∅ {i,j}).card : ℝ) - ((through A t {i} {j}).card : ℝ) -
      ((through A t {j} {i}).card : ℝ) := by
  have hpp : through A t {i,j} ∅ = (blocks A t).filter (fun B => i ∈ B.1 ∧ j ∈ B.1) := by
    ext B
    simp [mem_through, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hnn : through A t ∅ {i,j} = (blocks A t).filter (fun B => i ∈ B.2 ∧ j ∈ B.2) := by
    ext B
    simp [mem_through, Finset.insert_subset_iff, Finset.singleton_subset_iff]
  have hpn : through A t {i} {j} = (blocks A t).filter (fun B => i ∈ B.1 ∧ j ∈ B.2) := by
    ext B
    simp [mem_through, Finset.singleton_subset_iff]
  have hnp : through A t {j} {i} = (blocks A t).filter (fun B => i ∈ B.2 ∧ j ∈ B.1) := by
    ext B
    simp [mem_through, Finset.singleton_subset_iff, and_comm]
  rw [hpp, hnn, hpn, hnp]
  exact sum_blockVector_mul _ _ _

theorem gram_offdiag_bound {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    {i j : ℕ} (hi : i ∈ A) (hj : j ∈ A) (hne : i ≠ j) :
    |gram A t i j| ≤ 3 * ((A.card : ℝ) - 2) / 4 := by
  have hpp := pp_capacity hB3 t hi hj hne
  have hnn := nn_capacity hB3 t hi hj hne
  have hpn := pn_capacity hB3 t hi hj hne
  have hnp := pn_capacity hB3 t hj hi (Ne.symm hne)
  have h1 : 4*((through A t {i,j} ∅).card + (through A t ∅ {i,j}).card) ≤
      3*(A.card-2) := by omega
  have h2 : 4*((through A t {i} {j}).card + (through A t {j} {i}).card) ≤
      3*(A.card-2) := by omega
  have hk : 2 ≤ A.card := by
    have hs := Finset.card_le_card (show ({i,j} : Finset ℕ) ⊆ A from
      Finset.insert_subset_iff.mpr ⟨hi, Finset.singleton_subset_iff.mpr hj⟩)
    rwa [Finset.card_pair hne] at hs
  have h1R : (4:ℝ)*(((through A t {i,j} ∅).card:ℝ) + ((through A t ∅ {i,j}).card:ℝ)) ≤
      3*((A.card-2:ℕ):ℝ) := by exact_mod_cast h1
  have h2R : (4:ℝ)*(((through A t {i} {j}).card:ℝ) + ((through A t {j} {i}).card:ℝ)) ≤
      3*((A.card-2:ℕ):ℝ) := by exact_mod_cast h2
  rw [Nat.cast_sub hk] at h1R h2R
  norm_num only [Nat.cast_ofNat] at h1R h2R
  rw [gram_eq_roles, abs_le]
  have hp0 : (0:ℝ) ≤ ((through A t {i,j} ∅).card:ℝ) := by positivity
  have hn0 : (0:ℝ) ≤ ((through A t ∅ {i,j}).card:ℝ) := by positivity
  have hpn0 : (0:ℝ) ≤ ((through A t {i} {j}).card:ℝ) := by positivity
  have hnp0 : (0:ℝ) ≤ ((through A t {j} {i}).card:ℝ) := by positivity
  constructor <;> linarith

theorem gram_row_zero {A : Finset ℕ} {t : ℤ} (x : ℕ → ℝ)
    (hx : ∀ B ∈ blocks A t, (∑ j ∈ B.1, x j) = ∑ j ∈ B.2, x j) (i : ℕ) :
    (∑ j ∈ A, gram A t i j * x j) = 0 := by
  have hdot (B : Block) (hB : B ∈ blocks A t) :
      (∑ j ∈ A, blockVector B j * x j) = 0 := by
    obtain ⟨hp, hq, _⟩ := mem_blocks.mp hB
    simp only [blockVector, sub_mul, Finset.sum_sub_distrib]
    rw [sum_indicator_mul hp, sum_indicator_mul hq, hx B hB, sub_self]
  calc
    _ = ∑ j ∈ A, ∑ B ∈ blocks A t, blockVector B i * (blockVector B j * x j) := by
      simp only [gram, Finset.sum_mul, mul_assoc]
    _ = ∑ B ∈ blocks A t, ∑ j ∈ A, blockVector B i * (blockVector B j * x j) :=
      Finset.sum_comm
    _ = 0 := by
      apply Finset.sum_eq_zero
      intro B hB
      rw [← Finset.mul_sum, hdot B hB, mul_zero]

theorem degree_abs_bound {A : Finset ℕ} (hB3 : IsB3 A) (t : ℤ)
    {i : ℕ} (hi : i ∈ A) (hk : 2 ≤ A.card) (x : ℕ → ℝ)
    (hx : ∀ B ∈ blocks A t, (∑ j ∈ B.1, x j) = ∑ j ∈ B.2, x j) :
    (degree A t i : ℝ) * |x i| ≤ (3*((A.card : ℝ)-2)/4) * (∑ j ∈ A, |x j|) := by
  let c : ℝ := 3*((A.card : ℝ)-2)/4
  have hc : 0 ≤ c := by
    have hkR : (2:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast hk
    dsimp [c]
    linarith
  have hsum := Finset.sum_erase_add (s := A) (fun j => gram A t i j * x j) hi
  rw [gram_row_zero x hx i, gram_diag] at hsum
  have heq : (degree A t i : ℝ) * x i = -(∑ j ∈ A.erase i, gram A t i j * x j) := by
    linarith
  calc
    _ = |(degree A t i : ℝ) * x i| := by rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ (degree A t i : ℝ) by positivity)]
    _ = |∑ j ∈ A.erase i, gram A t i j * x j| := by rw [heq, abs_neg]
    _ ≤ ∑ j ∈ A.erase i, |gram A t i j * x j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ A.erase i, c * |x j| := by
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right
        (gram_offdiag_bound hB3 t hi (Finset.mem_erase.mp hj).2 (Ne.symm (Finset.mem_erase.mp hj).1))
        (abs_nonneg _)
    _ ≤ ∑ j ∈ A, c * |x j| := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.erase_subset _ _) (fun j _ _ => mul_nonneg hc (abs_nonneg (x j)))
    _ = _ := (Finset.mul_sum _ _ _).symm

end W34FourTwoDegree
