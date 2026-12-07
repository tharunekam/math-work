import CubicInverseCore

namespace E138Regularity.Higher
open Finset
open scoped BigOperators

/-- Once a marked weight has been smoothed by four original copies, its
relevant L² tail is controlled by the eighth powers of the raw spectrum. -/
theorem raw_eighth_spectrum_tail {I:Type*} (S:Finset I) (z:I→ℝ) (c:ℝ)
    (hz:∀ i∈S,0≤z i) (small:∀ i∈S,z i≤c) :
    (∑ i∈S,(z i)^8)≤c^6*∑ i∈S,(z i)^2 := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  calc
    _ = (z i)^6*(z i)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hz i hi) (small i hi) 6) (sq_nonneg _)

/-- A frequency cover only needs to contain the appreciable eighth moment.
The chord and omitted-tail contributions retain independent budgets. -/
theorem raw_eighth_chord_cover {I:Type*} [Fintype I] [DecidableEq I] (K:Finset I)
    (z chord:I→ℝ) (ρ:ℝ) (nonneg:∀ i,0≤chord i) (unit:∀ i,chord i≤2)
    (covered:∀ i∈K,chord i≤ρ) :
    (∑ i,(z i)^8*(chord i)^2)≤
      ρ^2*(∑ i,(z i)^8)+4*(∑ i∈(Finset.univ\K),(z i)^8) := by
  classical
  let f:=fun i=>(z i)^8*(chord i)^2
  have bound₁:(∑ i∈K,f i)≤ρ^2*(∑ i,(z i)^8) := by
    calc
      _ ≤ ∑ i∈K,ρ^2*(z i)^8 := by
        apply Finset.sum_le_sum
        intro i hi
        dsimp [f]
        rw [mul_comm (ρ^2)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (nonneg i) (covered i hi) 2) (by positivity)
      _ ≤ ∑ i,ρ^2*(z i)^8 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _=>by positivity)
      _ = _ := (Finset.mul_sum _ _ _).symm
  have bound₂:(∑ i∈(univ\K),f i)≤4*(∑ i∈(univ\K),(z i)^8) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    dsimp [f]
    rw [mul_comm (4:ℝ)]
    have c:(chord i)^2≤(2:ℝ)^2:=pow_le_pow_left₀ (nonneg i) (unit i) 2
    exact mul_le_mul_of_nonneg_left (by norm_num at c;exact c) (by positivity)
  have split: (∑ i,f i)=(∑ i∈K,f i)+∑ i∈(univ\K),f i := by
    rw [add_comm,Finset.sum_sdiff (Finset.subset_univ K)]
  exact split.trans_le (add_le_add bound₁ bound₂)

end E138Regularity.Higher
