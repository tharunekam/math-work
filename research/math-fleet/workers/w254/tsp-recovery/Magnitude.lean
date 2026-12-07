import OMAStatements.S_mo_515627

namespace OMA.TspRecovery
open OMA.S_mo_515627

noncomputable section

def inputWeight (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) : ℝ :=
  if i<n ∧ j<n then w i j else 0

def effectiveWeight (n : Nat) (w : Nat → Nat → ℝ) : Nat → Nat → ℝ :=
  undirected (inputWeight n w)

def squareRow (n : Nat) (w : Nat → Nat → ℝ) (i cols : Nat) : ℝ :=
  ∑ j ∈ Finset.range cols, effectiveWeight n w i j * effectiveWeight n w i j

def squareRows (n : Nat) (w : Nat → Nat → ℝ) (rows : Nat) : ℝ :=
  ∑ i ∈ Finset.range rows, squareRow n w i n

def inputMagnitude (n : Nat) (w : Nat → Nat → ℝ) : ℝ := 1 + squareRows n w n

theorem squareRow_zero (n : Nat) (w : Nat → Nat → ℝ) (i : Nat) :
    squareRow n w i 0 = 0 := by simp [squareRow]

theorem squareRow_succ (n : Nat) (w : Nat → Nat → ℝ) (i j : Nat) :
    squareRow n w i (j+1) = squareRow n w i j + effectiveWeight n w i j * effectiveWeight n w i j :=
  Finset.sum_range_succ _ _

theorem squareRows_zero (n : Nat) (w : Nat → Nat → ℝ) : squareRows n w 0 = 0 := by
  simp [squareRows]

theorem squareRows_succ (n : Nat) (w : Nat → Nat → ℝ) (i : Nat) :
    squareRows n w (i+1) = squareRows n w i + squareRow n w i n :=
  Finset.sum_range_succ _ _

theorem effectiveWeight_symm (n : Nat) (w : Nat → Nat → ℝ) (x y : Nat) :
    effectiveWeight n w x y = effectiveWeight n w y x := by
  simp only [effectiveWeight,undirected,Nat.min_comm x y,Nat.max_comm x y]

theorem inputMagnitude_one_le (n : Nat) (w : Nat → Nat → ℝ) :
    1 ≤ inputMagnitude n w := by
  have h : 0 ≤ squareRows n w n := Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => mul_self_nonneg (effectiveWeight n w i j)))
  exact le_add_of_nonneg_right h

theorem inputMagnitude_nonneg (n : Nat) (w : Nat → Nat → ℝ) :
    0 ≤ inputMagnitude n w := le_trans zero_le_one (inputMagnitude_one_le n w)

theorem effectiveWeight_abs_le (n : Nat) (w : Nat → Nat → ℝ) (x y : Nat) :
    |effectiveWeight n w x y| ≤ inputMagnitude n w := by
  by_cases bounds : x<n ∧ y<n
  · have first : effectiveWeight n w x y * effectiveWeight n w x y ≤ squareRow n w x n :=
      Finset.single_le_sum (fun j _ => mul_self_nonneg (effectiveWeight n w x j)) (Finset.mem_range.mpr bounds.2)
    have second : squareRow n w x n ≤ squareRows n w n := Finset.single_le_sum
      (fun i _ => Finset.sum_nonneg (fun j _ => mul_self_nonneg (effectiveWeight n w i j)))
      (Finset.mem_range.mpr bounds.1)
    have sqle := first.trans second
    change |effectiveWeight n w x y| ≤ 1 + squareRows n w n
    apply abs_le.mpr
    constructor <;> nlinarith [sq_nonneg (effectiveWeight n w x y - 1/2),sq_nonneg (effectiveWeight n w x y + 1/2)]
  · have bad : ¬(min x y < n ∧ max x y < n) := fun h => bounds
      ⟨Nat.lt_of_le_of_lt (Nat.le_max_left x y) h.2,Nat.lt_of_le_of_lt (Nat.le_max_right x y) h.2⟩
    have zero : effectiveWeight n w x y = 0 := by
      change (if min x y < n ∧ max x y < n then w (min x y) (max x y) else 0) = 0
      exact if_neg bad
    rw [zero,abs_zero]
    exact le_trans zero_le_one (inputMagnitude_one_le n w)

theorem shiftedWeight_symm (n : Nat) (w : Nat → Nat → ℝ) (p x y : Nat) :
    shifted (effectiveWeight n w) (fun v => -effectiveWeight n w p v) x y =
      shifted (effectiveWeight n w) (fun v => -effectiveWeight n w p v) y x := by
  unfold shifted
  rw [effectiveWeight_symm n w x y]
  exact add_right_comm _ _ _

theorem shiftedWeight_abs_le (n : Nat) (w : Nat → Nat → ℝ) (p x y : Nat) :
    |shifted (effectiveWeight n w) (fun v => -effectiveWeight n w p v) x y| ≤
      3*inputMagnitude n w := by
  let E := effectiveWeight n w
  let D := inputMagnitude n w
  have h₁ : |E x y| ≤ D := effectiveWeight_abs_le n w x y
  have h₂ : |E p x| ≤ D := effectiveWeight_abs_le n w p x
  have h₃ : |E p y| ≤ D := effectiveWeight_abs_le n w p y
  change |(E x y + -E p x) + -E p y| ≤ 3*D
  have hxy := abs_add_le (E x y) (-E p x)
  have hz := abs_add_le (E x y + -E p x) (-E p y)
  simp only [abs_neg] at hxy hz
  linarith

theorem shiftedMagnitude_nonneg (n : Nat) (w : Nat → Nat → ℝ) :
    0 ≤ 3*inputMagnitude n w :=
  mul_nonneg (by norm_num) (inputMagnitude_nonneg n w)

end
end OMA.TspRecovery
