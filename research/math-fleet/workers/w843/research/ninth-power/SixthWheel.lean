import NinthArithmetic
import SquareWheel

/-! The comparison product over both invertible classes modulo six. -/

namespace Fleet687.Bonferroni

open Finset

def sixthPair (j : ℕ) : ℝ :=
  ((6*(j:ℝ)+4)/(6*j+5))*((6*j+6)/(6*j+7))

theorem sixth_pairs_cube (k : ℕ) :
    (1:ℝ)/(6*k+1) ≤ (∏ j ∈ range k, sixthPair j)^3 := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [prod_range_succ, mul_pow]
    have atPair := sixth_wheel_pair (6*(k:ℝ)) (by positivity)
    have denomin : 0 < 6*(k:ℝ)+1 := by positivity
    have endpoint : 0 < 6*(k:ℝ)+7 := by positivity
    calc
      _ = (1/(6*(k:ℝ)+1))*((6*k+1)/(6*k+7)) := by
        push_cast
        field_simp [denomin.ne',endpoint.ne'] <;> ring
      _ ≤ _ := mul_le_mul ih atPair (by positivity)
        (pow_nonneg (prod_nonneg fun j _ => by unfold sixthPair; positivity) 3)

private def oddWheelWeight (n : ℕ) : ℝ :=
  if 3 < n ∧ n.Prime then 1-(n:ℝ)⁻¹ else 1

private theorem oddWeight_nonneg (n : ℕ) : 0 ≤ oddWheelWeight n := by
  unfold oddWheelWeight
  split_ifs with small
  · have one : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    apply sub_nonneg.mpr
    simpa only [one_div, inv_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) one
  · norm_num

private theorem oddWeight_lower {n : ℕ} (hn : 0 < n) :
    1-(n:ℝ)⁻¹ ≤ oddWheelWeight n := by
  unfold oddWheelWeight
  split_ifs <;> first | exact le_rfl | exact sub_le_self _ (by positivity)

private theorem oddWeight_clear {n d : ℕ} (divisor : d ∣ n) (small : d=2 ∨ d=3) :
    oddWheelWeight n = 1 := by
  unfold oddWheelWeight
  apply if_neg
  rintro ⟨large,prime⟩
  obtain one | self := (Nat.dvd_prime prime).mp divisor <;> omega

theorem sixth_pairs_le_odd_weights (k : ℕ) :
    (∏ j ∈ range k, sixthPair j) ≤ ∏ n ∈ range (6*k+2), oddWheelWeight n := by
  induction k with
  | zero => norm_num [prod_range_succ, oddWheelWeight]
  | succ k ih =>
    have two := oddWeight_clear (n := 6*k+2) (d := 2) (Nat.dvd_of_mod_eq_zero (by omega)) (Or.inl rfl)
    have three := oddWeight_clear (n := 6*k+3) (d := 3) (Nat.dvd_of_mod_eq_zero (by omega)) (Or.inr rfl)
    have four := oddWeight_clear (n := 6*k+4) (d := 2) (Nat.dvd_of_mod_eq_zero (by omega)) (Or.inl rfl)
    have six := oddWeight_clear (n := 6*k+6) (d := 2) (Nat.dvd_of_mod_eq_zero (by omega)) (Or.inl rfl)
    have ratio (n : ℕ) (hn : 0 < n) : ((n:ℝ)-1)/n ≤ oddWheelWeight n := by
      have nonzero : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      convert oddWeight_lower hn using 1
      field_simp [nonzero]
    have paired : sixthPair k ≤ oddWheelWeight (6*k+5)*oddWheelWeight (6*k+7) := by
      have fifth := ratio (6*k+5) (by omega)
      have seventh := ratio (6*k+7) (by omega)
      push_cast at fifth seventh
      unfold sixthPair
      apply mul_le_mul _ _ (by positivity) (oddWeight_nonneg _)
      · convert fifth using 1 <;> ring
      · convert seventh using 1 <;> ring
    rw [prod_range_succ]
    calc
      _ ≤ (∏ n ∈ range (6*k+2), oddWheelWeight n) *
            (oddWheelWeight (6*k+5)*oddWheelWeight (6*k+7)) :=
        mul_le_mul ih paired (by unfold sixthPair; positivity) (prod_nonneg fun n _ => oddWeight_nonneg n)
      _ = _ := by
        rw [show 6*(k+1)+2=(6*k+2)+1+1+1+1+1+1 by omega]
        conv_rhs =>
          rw [prod_range_succ, prod_range_succ, prod_range_succ,
            prod_range_succ, prod_range_succ, prod_range_succ]
        change _ = ((((((∏ n ∈ range (6*k+2), oddWheelWeight n) * oddWheelWeight (6*k+2)) *
          oddWheelWeight (6*k+3)) * oddWheelWeight (6*k+4)) * oddWheelWeight (6*k+5)) *
          oddWheelWeight (6*k+6)) * oddWheelWeight (6*k+7)
        rw [two,three,four,six]
        ring

private theorem sixth_density_step (n : ℕ) :
    fullPrimeDensity (n+1) = fullPrimeDensity n *
      (if (n+1).Prime then 1-((n+1 : ℕ) : ℝ)⁻¹ else 1) := by
  by_cases prime : (n+1).Prime
  · have add_prime : primesLE (n+1) = insert (n+1) (primesLE n) := by
      ext p
      constructor
      · intro member
        rcases mem_primesLE.mp member with ⟨small, good⟩
        by_cases last : p=n+1
        · exact mem_insert.mpr (Or.inl last)
        · exact mem_insert.mpr (Or.inr (mem_primesLE.mpr ⟨by omega, good⟩))
      · intro member
        rcases mem_insert.mp member with last | old
        · subst p
          exact mem_primesLE.mpr ⟨by omega, prime⟩
        · rcases mem_primesLE.mp old with ⟨small, good⟩
          exact mem_primesLE.mpr ⟨by omega, good⟩
    have fresh : n+1 ∉ primesLE n := by
      intro member
      have bound := (mem_primesLE.mp member).1
      omega
    simp only [fullPrimeDensity, add_prime, prod_insert fresh, if_pos prime]
    exact mul_comm ..
  · have same : primesLE (n+1) = primesLE n := by
      ext p
      constructor
      · intro member
        rcases mem_primesLE.mp member with ⟨small, good⟩
        have different : p ≠ n+1 := by
          intro eqn
          exact prime (eqn ▸ good)
        exact mem_primesLE.mpr ⟨by omega, good⟩
      · intro member
        rcases mem_primesLE.mp member with ⟨small, good⟩
        exact mem_primesLE.mpr ⟨by omega, good⟩
    simp only [fullPrimeDensity, same, if_neg prime, mul_one]

private theorem sixth_density_decreases (n : ℕ) :
    fullPrimeDensity (n+1) ≤ fullPrimeDensity n := by
  rw [sixth_density_step]
  split
  · have nonneg := (reciprocal_unit_interval (n+1)).1
    exact (mul_le_mul_of_nonneg_left (by linarith : 1-((n+1 : ℕ) : ℝ)⁻¹ ≤ 1)
      (full_density_nonneg n)).trans_eq (mul_one _)
  · simp

private theorem sixth_density_anti : Antitone fullPrimeDensity := by
  exact antitone_nat_of_succ_le sixth_density_decreases

private theorem density_eq_odd_product (x : ℕ) (hx : 3 ≤ x) :
    fullPrimeDensity x = (1/3)*∏ n ∈ range (x+1), oddWheelWeight n := by
  induction x, hx using Nat.le_induction with
  | base =>
    have small : primesLE 3 = ({2,3} : Finset ℕ) := by decide
    norm_num [fullPrimeDensity, small, prod_range_succ, oddWheelWeight]
  | succ n hn ih =>
    rw [sixth_density_step, ih]
    conv_rhs => rw [prod_range_succ]
    simp only [oddWheelWeight, show 3 < n+1 by omega, true_and]
    ring

/-- Comparing all prime factors with the two invertible classes modulo six
gives a cubic lower bound on the exact canonical wheel density. -/
theorem full_density_cube (x : ℕ) (hx : 2 ≤ x) : 1 ≤ 108*(x:ℝ)*(fullPrimeDensity x)^3 := by
  let k := (x+4)/6
  have lower : x ≤ 6*k+1 := by dsimp [k]; omega
  have upper : 6*k+1 ≤ 4*x := by dsimp [k]; omega
  have endpoint : 3 ≤ 6*k+1 := by dsimp [k]; omega
  let Q := fullPrimeDensity
  let model := ∏ j ∈ range k, sixthPair j
  have nonnegative : 0 ≤ model := prod_nonneg fun j _ => by unfold sixthPair; positivity
  have lowerOdd := sixth_pairs_le_odd_weights k
  have compare : model ≤ 3*Q (6*k+1) := by
    change model ≤ 3*fullPrimeDensity (6*k+1)
    rw [density_eq_odd_product _ endpoint]
    calc model ≤ ∏ n ∈ range (6*k+2), oddWheelWeight n := lowerOdd
         _ = _ := by ring
  have upperQ := sixth_density_anti lower
  have all : model ≤ 3*Q x := compare.trans
    (mul_le_mul_of_nonneg_left upperQ (by norm_num))
  have cube := (sixth_pairs_cube k).trans (pow_le_pow_left₀ nonnegative all 3)
  have den : (0:ℝ) < 6*k+1 := by positivity
  have initial := (div_le_iff₀ den).mp cube
  have bound : 6*(k:ℝ)+1 ≤ 4*x := by exact_mod_cast upper
  have good : 0 ≤ (3*Q x)^3 := by
    have nonneg : 0 ≤ Q x := full_density_nonneg x
    positivity
  calc
    (1:ℝ) ≤ (3*Q x)^3*(6*k+1) := initial
    _ ≤ (3*Q x)^3*(4*x) := mul_le_mul_of_nonneg_left bound good
    _ = 108*(x:ℝ)*(fullPrimeDensity x)^3 := by dsimp [Q]; ring

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sixth_pairs_cube
#print axioms Fleet687.Bonferroni.sixth_pairs_le_odd_weights

#print axioms Fleet687.Bonferroni.full_density_cube
