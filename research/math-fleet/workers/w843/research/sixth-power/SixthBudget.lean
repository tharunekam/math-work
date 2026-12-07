import SixthMoments
import SixthOrders

namespace Fleet687.Bonferroni

open Finset Nat

def sixthOuter : TerminalMode → ℝ
  | .full => 5/6
  | .middle => 71/100
  | .high => 35/100

def sixthAllowance (mode : TerminalMode) (j : ℕ) : ℝ :=
  if j=0 then sixthOuter mode else if j≤initialTwos mode then ((5:ℝ)/6)^3/3
  else if j<10 then ((5:ℝ)/6)^5/40 else (81/256)*(3/56)^((j-1)/2)

private theorem sixth_tail_budget (mode : TerminalMode) (n : ℕ) :
    (∑ j ∈ range n,sixthAllowance mode (10+j)) ≤
      2*(81/256 : ℝ)*(3/56)^4*(56/53) := by
  let R : ℝ := 3/56
  let A : ℝ := 81/256
  let F := fun j : ℕ => A*R^((j+9)/2)
  have cap : initialTwos mode≤3 := by cases mode <;> decide
  have same (j : ℕ) : sixthAllowance mode (10+j) = F j := by
    simp only [sixthAllowance,if_neg (show 10+j≠0 by omega),
      if_neg (show ¬10+j≤initialTwos mode by omega),if_neg (show ¬10+j<10 by omega)]
    change A*R^((10+j-1)/2)=A*R^((j+9)/2)
    rw [show 10+j-1=j+9 by omega]
  have paired (k : ℕ) : (∑ j ∈ range (2*k),F j) =
      A*R^4*(1+R)*(∑ j ∈ range k,R^j) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [show 2*(k+1)=(2*k+1)+1 by omega,sum_range_succ,sum_range_succ,ih,sum_range_succ]
      simp only [F,show (2*k+9)/2=k+4 by omega,show (2*k+1+9)/2=k+5 by omega,pow_add]
      ring
  have geom (k : ℕ) : (∑ j ∈ range k,R^j)+(56/53)*R^k=56/53 := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ,pow_succ]
      dsimp only [R] at ih ⊢
      linarith only [ih]
  have bound : (∑ j ∈ range n,R^j)≤56/53 := by
    have nonneg : 0≤(56/53)*R^n := by dsimp [R]; positivity
    linarith only [geom n,nonneg]
  calc
    _ = ∑ j ∈ range n,F j := sum_congr rfl fun j _ => same j
    _ ≤ ∑ j ∈ range (2*n),F j := sum_le_sum_of_subset_of_nonneg
      (range_mono (by omega)) (fun j _ _ => by dsimp [F,A,R]; positivity)
    _ = A*R^4*(1+R)*(∑ j ∈ range n,R^j) := paired n
    _ ≤ A*R^4*(1+R)*(56/53) := mul_le_mul_of_nonneg_left bound (by dsimp [A,R]; positivity)
    _ ≤ _ := by norm_num [A,R]

theorem sixth_budget (mode : TerminalMode) (m : ℕ) (hm : 10≤m) :
    (∑ j ∈ range m,sixthAllowance mode j) ≤ 511/512 := by
  have front : (∑ j ∈ range 10,sixthAllowance mode j)+2*(81/256 : ℝ)*(3/56)^4*(56/53) ≤ 511/512 := by
    cases mode <;> norm_num [sum_range_succ,sixthAllowance,sixthOuter,initialTwos]
  have split : (∑ j ∈ range m,sixthAllowance mode j) =
      (∑ j ∈ range 10,sixthAllowance mode j)+(∑ j ∈ range (m-10),sixthAllowance mode (10+j)) := by
    conv_lhs => rw [show m=10+(m-10) by omega,sum_range_add]
  rw [split]
  exact (add_le_add (le_refl _) (sixth_tail_budget mode (m-10))).trans front

theorem sixth_moments (x m : ℕ) (hm : 17≤m) (mode : TerminalMode)
    (outer : (∑ p ∈ reversedScaleBlock x m 0,(p:ℝ)⁻¹) ≤ sixthOuter mode) :
    let Q := reversedScaleBlock x m
    let v := fun p : ℕ => (p:ℝ)⁻¹
    (∀ j<m,0<blockTrunc (Q j) v (2*sixthOrder mode j)) ∧
    (∑ j ∈ range m,
      (blockTrunc (Q j) v (2*sixthOrder mode j)-blockTrunc (Q j) v (2*sixthOrder mode j+1))/
        blockTrunc (Q j) v (2*sixthOrder mode j) ≤ 511/512) := by
  let Q := reversedScaleBlock x m
  let v := fun p : ℕ => (p:ℝ)⁻¹
  have cap : initialTwos mode≤3 := by cases mode <;> decide
  have pos (j : ℕ) : 0<blockTrunc (Q j) v (2*sixthOrder mode j) := by
    have lb := scale_block_fifth x (m-1-j)
    have ub := (block_trunc_envelopes (Q j) v (fun p _ => reciprocal_unit_interval p) (sixthOrder mode j)).2
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/5) (lb.trans ub)
  refine ⟨fun j _ => pos j,(sum_le_sum ?_).trans (sixth_budget mode m (by omega))⟩
  intro j hj
  by_cases zero : j=0
  · subst j
    have h := (trunc_one_two_exact (Q 0) v).1
    have empty : blockTrunc (Q 0) v 0=1 := by simp [blockTrunc]
    change (blockTrunc (Q 0) v 0-blockTrunc (Q 0) v 1)/blockTrunc (Q 0) v 0 ≤ sixthOuter mode
    calc _ = ∑ p ∈ Q 0,v p := by rw [empty,h]; ring
         _ ≤ _ := outer
  by_cases two : j≤initialTwos mode
  · have estimates := (sixth_low_moments x (m-1-j) (by omega)).1.2
    simpa only [sixthAllowance,sixthOrder,if_neg zero,if_pos two,Nat.mul_one,Q,v,reversedScaleBlock] using estimates
  by_cases small : j<10
  · have estimates := (sixth_low_moments x (m-1-j) (by omega)).2.2
    simpa only [sixthAllowance,sixthOrder,if_neg zero,if_neg two,if_pos small,Q,v,reversedScaleBlock] using estimates
  · have rank : sixthOrder mode j=ninthOrder j := by
      simp only [sixthOrder,if_neg zero,if_neg two,if_neg small,ninthOrder,
        if_neg (show ¬(j=3 ∨ j=4) by omega),tenthOrder,if_neg (show ¬j<3 by omega),shiftedOrder]
    have old := (ninth_per_block x m (by omega)).2 j hj
    rw [rank]
    simpa only [sixthAllowance,if_neg zero,if_neg two,if_neg small,ninthError,
      if_neg (show ¬j<3 by omega),if_neg (show ¬j<5 by omega),Q,v] using old

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sixth_budget
#print axioms Fleet687.Bonferroni.sixth_moments
