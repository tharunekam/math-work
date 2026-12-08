import ExactOriginalAnchorIncidence

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical
open scoped BigOperators

/-- Mass in thin genuine rows is charged against missing original
sites. The ratio K/(J-K) is uniform in the number of transverse
contexts, and the marked set can be arbitrarily correlated. -/
theorem thin_original_row_cost {X H : Type*} [Fintype X] [Fintype H] (S : Finset (X × H))
    (K : ℝ) (kn : 0≤K) :
    let J : ℝ := Fintype.card H
    let bad := S.filter (fun w => ((originalAnchorRow S w.1).card:ℝ)≤K)
    (J-K)*(bad.card:ℝ)≤K*((Fintype.card X:ℝ)*J-(S.card:ℝ)) := by
  classical
  intro J bad
  let u (x : X) : ℝ := (originalAnchorRow S x).card
  have j0 : 0≤J := Nat.cast_nonneg _
  have bound (x : X) : u x≤J := by
    change ((originalAnchorRow S x).card:ℝ)≤(Fintype.card H:ℝ)
    exact_mod_cast Finset.card_le_univ (originalAnchorRow S x)
  have badSize : (bad.card:ℝ)=∑ x : X,u x*(if u x≤K then 1 else 0) := calc
    _ = ∑ w∈S, if u w.1≤K then (1:ℝ) else 0 := by simp [bad,u]
    _ = _ := original_row_sum S (fun x => if u x≤K then 1 else 0)
  have total : (S.card:ℝ)=∑ x : X,u x := by
    simpa only [u,sum_const,nsmul_eq_mul,mul_one] using original_row_sum S (fun _ => 1)
  have point (x : X) : (J-K)*(u x*(if u x≤K then 1 else 0))≤K*(J-u x) := by
    by_cases small : u x≤K
    · rw [if_pos small,mul_one]
      have charged := mul_nonpos_of_nonneg_of_nonpos j0 (sub_nonpos.mpr small)
      nlinarith only [charged]
    · rw [if_neg small,mul_zero,mul_zero]
      exact mul_nonneg kn (sub_nonneg.mpr (bound x))
  have sum := Finset.sum_le_sum (s:=univ) (fun x _ => point x)
  rw [←mul_sum,←badSize,←mul_sum,sum_sub_distrib,←total,sum_const,card_univ,nsmul_eq_mul] at sum
  exact sum

end E138Regularity.PhysicalProbeSampling
