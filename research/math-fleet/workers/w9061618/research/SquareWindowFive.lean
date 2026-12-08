import SquareWindowEnergy

/-!
Removing the first two impossible indices sharpens the square-window area to 153/32.
Each index whose scheduled degree exceeds the stated threshold consumes part of that area.
-/

namespace DenseSidon.WindowEnergy

open Finset
open scoped BigOperators

/-- Removing the first two square checkpoints leaves endpoint-ratio mass at most 1/96. -/
theorem square_ratio_sum_le_from_two (S : Finset ℕ) (late : ∀ j ∈ S, 2 ≤ j) :
    (∑ j ∈ S, (2 : ℚ)^((j+1)*(j+1)) / 2^((j+2)*(j+2))) ≤ 1/96 := by
  classical
  have zero : 0 ∉ S := fun h => by have := late 0 h; omega
  have one : 1 ∉ S := fun h => by have := late 1 h; omega
  have cap := square_ratio_sum_le (insert 0 (insert 1 S))
  rw [Finset.sum_insert (by simp [zero]), Finset.sum_insert one] at cap
  norm_num at cap
  linarith

/-- The 1/96 endpoint tail and the bound 3M for the squared prefix count
give the uniform rational square-energy bound 153/32. -/
theorem square_window_bound_from_two {ι : Type*} [DecidableEq ι]
    (U : Finset ι) (S : Finset ℕ) (shell : ℕ → Finset ι)
    (late : ∀ j ∈ S, 2 ≤ j)
    (disjoint : Set.PairwiseDisjoint (S : Set ℕ) shell)
    (sub : ∀ j ∈ S, shell j ⊆ U) (c : ι → ℚ) (P : ℕ → ℚ) {W : ℚ}
    (hw : 0 < W)
    (width : ∀ j ∈ S, ((shell j).card : ℚ)*W ≤ (2 : ℚ)^((j+2)*(j+2)))
    (energy : (∑ i ∈ U, (c i)^2) ≤ 4*W)
    (old : ∀ j ∈ S, (P j)^2 ≤ 3*(2 : ℚ)^((j+1)*(j+1))) :
    (∑ j ∈ S, (P j + ∑ i ∈ shell j, c i)^2 / (2 : ℚ)^((j+2)*(j+2))) ≤ 153/32 := by
  classical
  let N := fun j : ℕ => (2 : ℚ)^((j+2)*(j+2))
  let M := fun j : ℕ => (2 : ℚ)^((j+1)*(j+1))
  let E := fun j => ∑ i ∈ shell j, (c i)^2
  have cover : S.biUnion shell ⊆ U := by
    intro i hi
    obtain ⟨j, hj, h⟩ := Finset.mem_biUnion.mp hi
    exact sub j hj h
  have used : (∑ j ∈ S, E j) ≤ 4*W := by
    change (∑ j ∈ S, ∑ i ∈ shell j, (c i)^2) ≤ _
    rw [← Finset.sum_biUnion disjoint]
    exact (Finset.sum_le_sum_of_subset_of_nonneg cover (fun i _ _ => sq_nonneg (c i))).trans energy
  have scaled : (∑ j ∈ S, E j/W) ≤ 4 := by
    rw [← Finset.sum_div]
    exact (div_le_iff₀ hw).2 used
  have ratio : (∑ j ∈ S, M j/N j) ≤ 1/96 := square_ratio_sum_le_from_two S late
  have one (j : ℕ) (hj : j ∈ S) :
      (P j + ∑ i ∈ shell j, c i)^2 / N j ≤ (9/8)*(E j/W) + 27*(M j/N j) := by
    let H := ∑ i ∈ shell j, c i
    have pos : 0 < N j := by dsimp only [N]; positivity
    have previous : (P j)^2 ≤ 3*M j := old j hj
    have upper : (P j+H)^2 ≤ (9/8)*H^2 + 9*(P j)^2 := by
      nlinarith [sq_nonneg (H-8*P j)]
    have closed : H^2/N j ≤ E j/W := shell_cauchy _ _ pos hw (width j hj)
    have prev := div_le_div_of_nonneg_right previous pos.le
    rw [mul_div_assoc] at prev
    have divided := div_le_div_of_nonneg_right upper pos.le
    rw [add_div, mul_div_assoc, mul_div_assoc] at divided
    change (P j+H)^2 / N j ≤ _
    linarith
  change (∑ j ∈ S, (P j + ∑ i ∈ shell j, c i)^2 / N j) ≤ _
  calc
    _ ≤ ∑ j ∈ S, ((9/8)*(E j/W) + 27*(M j/N j)) := Finset.sum_le_sum one
    _ = (9/8)*(∑ j ∈ S, E j/W) + 27*(∑ j ∈ S, M j/N j) := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith

/-- In an admissible window, a fixed slope can occur at fewer than five
times four to the r checkpoints. -/
theorem fast_schedule_size_five (S : Finset ℕ) (count degree : ℕ → ℕ) (r : ℕ)
    (area : (∑ j ∈ S, (count j : ℚ)^2 / (2 : ℚ)^((j+2)*(j+2))) ≤ 153/32)
    (degree_ok : ∀ j ∈ S, 2 < degree j)
    (slope : ∀ j ∈ S, (j+2)*(j+2) ≤ r*degree j)
    (hit : ∀ j ∈ S, ((2 : ℕ)^((j+2)*(j+2)))^(degree j-2) ≤ (count j)^(2*degree j)) :
    S.card < 5*4^r := by
  have mass (j : ℕ) (hj : j ∈ S) :
      (1 : ℚ)/4^r ≤ (count j : ℚ)^2/(2 : ℚ)^((j+2)*(j+2)) := by
    have integer := scheduled_mass (degree_ok j hj) (slope j hj) (hit j hj)
    have h : (2 : ℚ)^((j+2)*(j+2)) ≤ (4 : ℚ)^r*(count j : ℚ)^2 := by exact_mod_cast integer
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    simpa only [one_mul, mul_comm] using h
  have cap : (S.card : ℚ)/(4 : ℚ)^r ≤ 153/32 := calc
    _ = ∑ _j ∈ S, (1 : ℚ)/4^r := by simp [div_eq_mul_inv, nsmul_eq_mul]
    _ ≤ _ := (Finset.sum_le_sum mass).trans area
  have hsmall : (S.card : ℚ) < 5*(4 : ℚ)^r :=
    (div_lt_iff₀ (by positivity)).mp (lt_of_le_of_lt cap (by norm_num))
  exact_mod_cast hsmall

end DenseSidon.WindowEnergy

#print axioms DenseSidon.WindowEnergy.square_ratio_sum_le_from_two
#print axioms DenseSidon.WindowEnergy.square_window_bound_from_two
#print axioms DenseSidon.WindowEnergy.fast_schedule_size_five
