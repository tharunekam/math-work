import NinthMoments
import NinthModulus

/-! Relative errors of the five outer truncations and the factorial tail. -/

namespace Fleet687.Bonferroni

open Finset Nat

private theorem ninth_factorial_decay (j : ℕ) :
    5*(3/2 : ℝ)^(5+2*j)/((5+2*j).factorial : ℝ) ≤
      (81/256)*(3/56 : ℝ)^j := by
  have factorial : (120 : ℝ)*42^j ≤ ((5+2*j).factorial : ℝ) := by
    exact_mod_cast paired_factorial_decay j
  have ratio : (((3/2 : ℝ)^2)^j)/(42 : ℝ)^j = (3/56 : ℝ)^j := by
    rw [← div_pow]
    norm_num
  calc
    _ ≤ (5*(3/2 : ℝ)^(5+2*j))/(120*(42 : ℝ)^j) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) factorial
    _ = (81/256)*((((3/2 : ℝ)^2)^j)/(42 : ℝ)^j) := by
      rw [pow_add, pow_mul]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring
    _ = _ := by rw [ratio]

private def topError : ℝ := ((49:ℝ)/50)^3/(6*(99/200))
private def nextError : ℝ := ((49:ℝ)/50)^5/40
def ninthError (j : ℕ) : ℝ :=
  if j < 3 then topError else if j < 5 then nextError else (81/256)*(3/56 : ℝ)^((j-1)/2)

theorem ninthError_sum (m : ℕ) : (∑ j ∈ range m, ninthError j) ≤ 511/512 := by
  have paired (n : ℕ) :
      (∑ j ∈ range (2*n+5), ninthError j) =
        3*topError + 2*nextError + 2*(81/256)*(3/56)^2*∑ j ∈ range n, (3/56 : ℝ)^j := by
    induction n with
    | zero => norm_num [Finset.sum_range_succ, ninthError, topError, nextError]
    | succ n ih =>
      rw [show 2*(n+1)+5=(2*n+5)+1+1 by omega, sum_range_succ, sum_range_succ, ih, sum_range_succ]
      simp only [ninthError, if_neg (show ¬2*n+5<3 by omega), if_neg (show ¬2*n+5<5 by omega),
        if_neg (show ¬(2*n+5)+1<3 by omega), if_neg (show ¬(2*n+5)+1<5 by omega),
        show ((2*n+5)-1)/2=n+2 by omega, show (((2*n+5)+1)-1)/2=n+2 by omega]
      rw [pow_add]
      ring
  have series (n : ℕ) :
      (∑ j ∈ range n, (3/56 : ℝ)^j) + (56/53)*(3/56 : ℝ)^n = 56/53 := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, pow_succ]; linarith only [ih]
  have each (j : ℕ) : 0 ≤ ninthError j := by
    unfold ninthError topError nextError
    split <;> try split <;> positivity
  have longer : (∑ j ∈ range m, ninthError j) ≤ ∑ j ∈ range (2*m+5), ninthError j :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun j _ _ => each j)
  have remnant : 0 ≤ (3/56 : ℝ)^m := by positivity
  rw [paired] at longer
  dsimp only [topError, nextError] at longer
  linarith only [longer, series m, remnant, ninth_relative_budget]

theorem ninth_per_block (x m : ℕ) (large : 12 ≤ m) :
    let Q := reversedScaleBlock x m
    let v := fun p : ℕ => (p:ℝ)⁻¹
    (∀ j < m, 0 < blockTrunc (Q j) v (2*ninthOrder j)) ∧
    (∀ j ∈ range m,
      (blockTrunc (Q j) v (2*ninthOrder j) - blockTrunc (Q j) v (2*ninthOrder j+1)) /
        blockTrunc (Q j) v (2*ninthOrder j) ≤ ninthError j) := by
  let Q := reversedScaleBlock x m
  let v := fun p : ℕ => (p:ℝ)⁻¹
  let u := fun j => blockTrunc (Q j) v (2*ninthOrder j)
  let l := fun j => blockTrunc (Q j) v (2*ninthOrder j+1)
  have nonneg (p : ℕ) : 0 ≤ v p := by dsimp [v]; positivity
  have small (j p : ℕ) (hp : p ∈ Q j) : v p ≤ 1 := by
    have natural : 1 ≤ p := (by decide : 1 ≤ 2).trans (mem_scaleBlock.mp hp).1.two_le
    have low : (1:ℝ) ≤ p := by exact_mod_cast natural
    simpa only [v,one_div_one,one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) low
  have base (j : ℕ) : 1/5 ≤ u j := by
    apply (scale_block_fifth x (m-1-j)).trans
    exact (block_trunc_envelopes (Q j) v (fun p hp => ⟨nonneg p,small j p hp⟩) (ninthOrder j)).2
  have each (j : ℕ) (_hj : j ∈ range m) : (u j - l j)/u j ≤ ninthError j := by
    by_cases top : j < 3
    · have result := (large_block_cubic_loss x (m-1-j) (by omega)).2
      have rank : ninthOrder j = 1 := by simp [ninthOrder, tenthOrder, top, show ¬ (j=3 ∨ j=4) by omega]
      simpa only [ninthError,topError,if_pos top,u,l,v,Q,reversedScaleBlock,rank,Nat.mul_one] using result
    by_cases middle : j < 5
    · have result := (large_block_quintic_loss x (m-1-j) (by omega)).2
      have rank : ninthOrder j = 2 := if_pos (by omega : j=3 ∨ j=4)
      simpa only [ninthError,nextError,if_neg top,if_pos middle,u,l,v,Q,reversedScaleBlock,rank] using result
    · let s := 5+2*((j-1)/2)
      have rank : s = 2*ninthOrder j+1 := by
        simp only [s, ninthOrder, if_neg (show ¬ (j=3 ∨ j=4) by omega), tenthOrder, if_neg top, shiftedOrder]
        omega
      have moment := factorial_rankMass (Q j) v nonneg s
      have power := pow_le_pow_left₀ (sum_nonneg fun p _ => nonneg p) (scale_block_mass x (m-1-j)) s
      have raw := moment.trans power
      have gap : ((s.factorial:ℕ):ℝ) * (u j - l j) ≤ (3/2:ℝ)^s := by
        dsimp only [u,l]
        rw [block_trunc_gap, ← rank]
        exact raw
      have pos : 0 < u j := lt_of_lt_of_le (by norm_num) (base j)
      have fp : (0:ℝ) < s.factorial := by exact_mod_cast Nat.factorial_pos s
      have num : u j - l j ≤ (3/2:ℝ)^s/(s.factorial:ℝ) := by
        apply (le_div_iff₀ fp).mpr
        simpa only [mul_comm (u j-l j)] using gap
      calc
        _ ≤ ((3/2:ℝ)^s/(s.factorial:ℝ))/(1/5) :=
          (div_le_div_of_nonneg_right num pos.le).trans
            (div_le_div_of_nonneg_left (by positivity) (by norm_num) (base j))
        _ = 5*(3/2:ℝ)^s/(s.factorial:ℝ) := by ring
        _ ≤ ninthError j := by simpa only [ninthError,if_neg top,if_neg middle,s] using ninth_factorial_decay ((j-1)/2)
  exact ⟨fun j _ => lt_of_lt_of_le (by norm_num) (base j),each⟩


theorem ninth_block_moments (x m : ℕ) (large : 12 ≤ m) :
    let Q := reversedScaleBlock x m
    let v := fun p : ℕ => (p:ℝ)⁻¹
    (∀ j < m, 0 < blockTrunc (Q j) v (2*ninthOrder j)) ∧
    (∑ j ∈ range m,
      (blockTrunc (Q j) v (2*ninthOrder j) - blockTrunc (Q j) v (2*ninthOrder j+1)) /
        blockTrunc (Q j) v (2*ninthOrder j) ≤ 511/512) := by
  have perBlock := ninth_per_block x m large
  exact ⟨perBlock.1,(sum_le_sum perBlock.2).trans (ninthError_sum m)⟩

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.ninthError_sum
#print axioms Fleet687.Bonferroni.ninth_per_block
#print axioms Fleet687.Bonferroni.ninth_block_moments
