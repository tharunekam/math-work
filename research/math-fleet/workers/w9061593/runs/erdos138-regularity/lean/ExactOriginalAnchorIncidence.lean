import OriginalAnchorThirdMoment

namespace E138Regularity.PhysicalProbeSampling
open Finset Classical
open scoped BigOperators

noncomputable def originalAnchorRow {X H : Type*} [Fintype H] (S : Finset (X × H)) (x : X) : Finset H :=
  univ.filter (fun t => (x,t)∈S)

noncomputable def originalPairSites {X H : Type*} (S : Finset (X × H)) (a : H × H) : Finset (X × H) :=
  S.filter (fun w => (w.1,a.1)∈S ∧ (w.1,a.2)∈S)

theorem original_row_sum {X H : Type*} [Fintype X] [Fintype H] (S : Finset (X × H)) (g : X → ℝ) :
    (∑ w∈S, g w.1)=∑ x : X, ((originalAnchorRow S x).card:ℝ)*g x := by
  classical
  calc
    _ = ∑ w : X × H, if w∈S then g w.1 else 0 := by rw [←sum_filter]; simp
    _ = ∑ x : X, ∑ y : H, if (x,y)∈S then g x else 0 := Fintype.sum_prod_type _
    _ = _ := by
      apply sum_congr rfl
      intro x _
      rw [←sum_filter,sum_const,nsmul_eq_mul]
      rfl

/-- Summing the number of retained original sites over distinct fixed
anchor pairs counts exactly u squared times u minus one in each row,
where u is the original row's size. -/
theorem original_distinct_pair_incidence {X H : Type*} [Fintype X] [Fintype H] (S : Finset (X × H)) :
    (∑ a∈(univ : Finset H).offDiag, ((originalPairSites S a).card:ℝ))=
      ∑ x : X, ((originalAnchorRow S x).card:ℝ)^2*(((originalAnchorRow S x).card:ℝ)-1) := by
  classical
  let U := originalAnchorRow S
  let B := (univ : Finset H).offDiag
  have good (a : H × H) : ((originalPairSites S a).card:ℝ)=
      ∑ w∈S, if (w.1,a.1)∈S ∧ (w.1,a.2)∈S then (1:ℝ) else 0 := by
    simp [originalPairSites]
  have pairset (x : X) : B.filter (fun a : H × H => (x,a.1)∈S ∧ (x,a.2)∈S)=(U x).offDiag := by
    ext a
    simp [B,U,originalAnchorRow,Finset.mem_offDiag,and_assoc,and_left_comm,and_comm]
  have per (w : X × H) : (∑ a∈B, if (w.1,a.1)∈S ∧ (w.1,a.2)∈S then (1:ℝ) else 0)=
      ((U w.1).card:ℝ)*(((U w.1).card:ℝ)-1) := by
    calc
      _ = ((B.filter (fun a : H × H => (w.1,a.1)∈S ∧ (w.1,a.2)∈S)).card:ℝ) := by simp
      _ = (((U w.1).offDiag).card:ℝ) := by rw [pairset]
      _ = _ := by
        rw [Finset.offDiag_card,Nat.cast_sub (Nat.le_mul_self _),Nat.cast_mul]
        ring
  change (∑ a∈B, ((originalPairSites S a).card:ℝ))=_
  simp_rw [good]
  rw [sum_comm]
  simp_rw [per]
  rw [original_row_sum S (fun x => ((U x).card:ℝ)*(((U x).card:ℝ)-1))]
  apply sum_congr rfl
  intro x _
  dsimp only [U]
  ring

end E138Regularity.PhysicalProbeSampling
