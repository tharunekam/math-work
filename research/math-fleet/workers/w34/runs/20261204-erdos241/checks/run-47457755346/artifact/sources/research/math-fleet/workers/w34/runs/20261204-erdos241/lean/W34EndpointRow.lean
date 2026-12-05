import W34PackingGap
import W34SignedPairCapacity

/-! # A row estimate for the actual signed block Gram matrix -/

open scoped BigOperators
open W34Signed W34PackingFamily W34PackingVectors W34PackingGap W34SignedPairCapacity

namespace W34EndpointRow

def incident (F : Finset Block) (i : ℕ) : Finset Block :=
  F.filter (fun B => i ∈ B.1 ∪ B.2)

theorem gram_off_abs {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ} {F : Finset Block}
    (hF : F ⊆ properBlocks A t) (hk : 2 ≤ A.card) {i j : ℕ}
    (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) :
    |gram F i j| ≤ (A.card:ℝ)-2 := by
  let p := (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.1)).card
  let n := (F.filter (fun B => i ∈ B.2 ∧ j ∈ B.2)).card
  let u := (F.filter (fun B => i ∈ B.1 ∧ j ∈ B.2)).card
  let v := (F.filter (fun B => i ∈ B.2 ∧ j ∈ B.1)).card
  have hp : 3*p ≤ A.card-2 := positive_pair_block_capacity hB3 hF hi hj hij
  have hn : 3*n ≤ A.card-2 := negative_pair_block_capacity hB3 hF hi hj hij
  have hu : 4*u ≤ 2*(A.card-2) := opposite_pair_block_capacity hB3 hF hi hj hij
  have hv : 4*v ≤ 2*(A.card-2) := by
    simpa only [v,and_comm] using opposite_pair_block_capacity hB3 hF hj hi (Ne.symm hij)
  have hc : ((A.card-2:ℕ):ℝ) = (A.card:ℝ)-2 := by norm_num [Nat.cast_sub hk]
  have hs : (p:ℝ)+(n:ℝ) ≤ (A.card:ℝ)-2 := by
    rw [← hc]
    exact_mod_cast (show p+n ≤ A.card-2 by omega)
  have ho : (u:ℝ)+(v:ℝ) ≤ (A.card:ℝ)-2 := by
    rw [← hc]
    exact_mod_cast (show u+v ≤ A.card-2 by omega)
  rw [gram,sum_blockVector_mul]
  change |(p:ℝ)+(n:ℝ)-(u:ℝ)-(v:ℝ)| ≤ _
  have hs0 : 0 ≤ (p:ℝ)+(n:ℝ) := by positivity
  have ho0 : 0 ≤ (u:ℝ)+(v:ℝ) := by positivity
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem gram_diag_degree {A : Finset ℕ} {t : ℤ} {F : Finset Block}
    (hF : F ⊆ properBlocks A t) (i : ℕ) :
    gram F i i = ((incident F i).card:ℝ) := by
  simpa only [gram,incident,pow_two] using sum_blockVector_sq hF i

theorem abs_incidence_sum {A : Finset ℕ} {t : ℤ} {F : Finset Block}
    (hF : F ⊆ properBlocks A t) (i : ℕ) :
    |∑ B ∈ F, blockVector B i| ≤ ((incident F i).card:ℝ) := by
  calc
    _ ≤ ∑ B ∈ F, |blockVector B i| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ B ∈ F, blockVector B i ^ 2 := by
      apply Finset.sum_congr rfl
      intro B _
      by_cases hp : i ∈ B.1 <;> by_cases hn : i ∈ B.2 <;> norm_num [blockVector,hp,hn]
    _ = _ := sum_blockVector_sq hF i

theorem gram_centered_dot {A : Finset ℕ} {t : ℤ} {F : Finset Block}
    (hF : F ⊆ properBlocks A t) (i : ℕ) :
    (∑ j ∈ A, gram F i j * centeredLabel A j) =
      (∑ B ∈ F, blockVector B i) * (t:ℝ) := by
  calc
    _ = ∑ j ∈ A, ∑ B ∈ F, blockVector B i * (blockVector B j * centeredLabel A j) := by
      simp only [gram,Finset.sum_mul,mul_assoc]
    _ = ∑ B ∈ F, ∑ j ∈ A, blockVector B i * (blockVector B j * centeredLabel A j) := Finset.sum_comm
    _ = ∑ B ∈ F, blockVector B i * (t:ℝ) := by
      apply Finset.sum_congr rfl
      intro B hB
      rw [← Finset.mul_sum,blockVector_centered_dot (hF hB)]
    _ = _ := (Finset.sum_mul _ _ _).symm

theorem endpoint_degree_bound {A : Finset ℕ} (hB3 : IsB3 A) {t : ℤ} {F : Finset Block}
    (hF : F ⊆ properBlocks A t) (hk : 2 ≤ A.card) {i : ℕ} (hi : i ∈ A) :
    ((incident F i).card:ℝ) * |centeredLabel A i| ≤
      ((incident F i).card:ℝ)*|(t:ℝ)| + ((A.card:ℝ)-2)*(∑ j ∈ A, |centeredLabel A j|) := by
  let x := centeredLabel A
  let d : ℝ := ((incident F i).card:ℝ)
  let c : ℝ := ∑ B ∈ F, blockVector B i
  let e : ℝ := ∑ j ∈ A.erase i, gram F i j * x j
  have hk' : 0 ≤ (A.card:ℝ)-2 := by
    have hn : (2:ℝ) ≤ (A.card:ℝ) := by exact_mod_cast hk
    linarith
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have hc : |c| ≤ d := abs_incidence_sum hF i
  have he : |e| ≤ ((A.card:ℝ)-2)*(∑ j ∈ A, |x j|) := by
    calc
      _ ≤ ∑ j ∈ A.erase i, |gram F i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ A.erase i, ((A.card:ℝ)-2)*|x j| := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right
          (gram_off_abs hB3 hF hk hi (Finset.mem_erase.mp hj).2 (Ne.symm (Finset.mem_erase.mp hj).1))
          (abs_nonneg _)
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        intro j _ _
        exact mul_nonneg hk' (abs_nonneg _)
  have hsplit := Finset.sum_erase_add A (fun j => gram F i j * x j) hi
  change e + gram F i i * x i = ∑ j ∈ A, gram F i j * centeredLabel A j at hsplit
  rw [gram_centered_dot hF i,gram_diag_degree hF i] at hsplit
  change e + d*x i = c*(t:ℝ) at hsplit
  have hlin : d*x i = c*(t:ℝ)-e := by linarith only [hsplit]
  change d*|x i| ≤ d*|(t:ℝ)| + ((A.card:ℝ)-2)*(∑ j ∈ A, |x j|)
  calc
    _ = |d*x i| := by rw [abs_mul,abs_of_nonneg hd]
    _ = |c*(t:ℝ)-e| := by rw [hlin]
    _ ≤ |c*(t:ℝ)| + |e| := by simpa using abs_sub_le (c*(t:ℝ)) 0 e
    _ ≤ _ := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hc (abs_nonneg _)) he

end W34EndpointRow
