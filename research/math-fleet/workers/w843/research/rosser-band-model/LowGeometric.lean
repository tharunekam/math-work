import LowShellBudget

namespace Fleet687.Rosser

/-- The one-shell relative error estimate from a reciprocal mass at most
4/5 and an even upper factor at least 1/5. -/
noncomputable def lowLoss (k : ℕ) : ℝ :=
  5*(4/5:ℝ)^(5+2*k)/((5+2*k).factorial:ℝ)

private theorem lowLoss_step (k : ℕ) :
    lowLoss (k+1) * ((6+2*(k:ℝ))*(7+2*(k:ℝ))) = lowLoss k * (4/5:ℝ)^2 := by
  let n := 5+2*k
  have index : 5+2*(k+1)=n+2 := by dsimp [n]; omega
  have first : (6+2*(k:ℝ))=(n:ℝ)+1 := by dsimp [n]; push_cast; ring
  have second : (7+2*(k:ℝ))=(n:ℝ)+2 := by dsimp [n]; push_cast; ring
  have nonzero : (n.factorial:ℝ)≠0 := by exact_mod_cast Nat.factorial_ne_zero n
  unfold lowLoss
  rw [index,first,second,pow_add,show (n+2).factorial=(n+2)*((n+1)*n.factorial) by
    rw [Nat.factorial_succ,Nat.factorial_succ]]
  change _=5*(4/5:ℝ)^n/(n.factorial:ℝ)*(4/5:ℝ)^2
  push_cast
  have one : (n:ℝ)+1≠0 := by positivity
  have two : (n:ℝ)+2≠0 := by positivity
  field_simp [nonzero,one,two] <;> ring

theorem lowLoss_geometric (k : ℕ) :
    lowLoss k ≤ (1/72:ℝ)*(1/64:ℝ)^k := by
  induction k with
  | zero => norm_num [lowLoss,Nat.factorial]
  | succ k ih =>
    have nonneg : 0≤lowLoss (k+1) := by unfold lowLoss; positivity
    have product : (42:ℝ)≤(6+2*(k:ℝ))*(7+2*(k:ℝ)) := by nlinarith [Nat.cast_nonneg (R:=ℝ) k,sq_nonneg (k:ℝ)]
    have step := (mul_le_mul_of_nonneg_left product nonneg).trans_eq (lowLoss_step k)
    have previous : 0≤lowLoss k := by unfold lowLoss; positivity
    rw [pow_succ]
    linarith only [step,previous,ih]

noncomputable def remainderBudget (j : ℕ) : ℝ :=
  (if j%2=0 then 128/4536 else 65/4536)*(1/64:ℝ)^(j/2)

private theorem tail_step (j : ℕ) :
    remainderBudget j=(1/72:ℝ)*(1/64:ℝ)^(j/2)+remainderBudget (j+1) := by
  by_cases even : j%2=0
  · have odd : (j+1)%2≠0 := by omega
    have same : (j+1)/2=j/2 := by omega
    simp only [remainderBudget,if_pos even,if_neg odd,same]
    ring
  · have isEven : (j+1)%2=0 := by omega
    have after : (j+1)/2=j/2+1 := by omega
    simp only [remainderBudget,if_neg even,if_pos isEven,after,pow_succ]
    ring

/-- For every finite number of low dyadic shells, the initial even ranks
4,4,6,6,... leave less than a thirty-second of total relative error. -/
theorem low_shell_total (m : ℕ) (loss : ℕ → ℝ)
    (estimate : ∀ j<m, loss j≤lowLoss (j/2)) : (∑ j∈Finset.range m, loss j) ≤ 1/32 := by
  have keep (n : ℕ) (bound : n≤m) :
      (∑ j∈Finset.range n, loss j)+remainderBudget n ≤ remainderBudget 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ]
      have prior := ih (by omega)
      have term := (estimate n (by omega)).trans (lowLoss_geometric (n/2))
      linarith only [prior,term,tail_step n]
  have positive : 0≤remainderBudget m := by unfold remainderBudget; split <;> positivity
  have initial : remainderBudget 0≤1/32 := by norm_num [remainderBudget]
  linarith only [keep m (Nat.le_refl _),positive,initial]

end Fleet687.Rosser

#print axioms Fleet687.Rosser.lowLoss_geometric
#print axioms Fleet687.Rosser.low_shell_total
