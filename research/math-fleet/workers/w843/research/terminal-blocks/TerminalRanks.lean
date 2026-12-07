import NinthBudget
import EighthArithmetic
import TerminalMass

namespace Fleet687.Bonferroni

open Finset Nat

inductive TerminalMode where
  | full | middle | high
  deriving DecidableEq

def terminalOrder (mode : TerminalMode) (j : ℕ) : ℕ :=
  if j=0 ∧ mode≠.full then 0 else if j=2 ∧ mode=.middle then 2 else ninthOrder j

def outerAllowance : TerminalMode → ℝ
  | .full => 1
  | .middle => 61/100
  | .high => 3/10

def terminalAllowance (mode : TerminalMode) (j : ℕ) : ℝ :=
  if j=0 ∧ mode≠.full then outerAllowance mode
  else if j=2 ∧ mode=.middle then ((49:ℝ)/50)^5/40 else ninthError j

private theorem pair_change (m : ℕ) (hm : 3 ≤ m) (f g : ℕ → ℝ)
    (same : ∀ j, j≠0 → j≠2 → f j = g j) (pair : f 0+f 2 ≤ g 0+g 2) :
    (∑ j ∈ range m, f j) ≤ ∑ j ∈ range m, g j := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [sum_range_succ, sum_range_zero, zero_add]
    rw [same 1 (by decide) (by decide)]
    linarith only [pair]
  | succ n hn ih =>
    rw [sum_range_succ, sum_range_succ, same n (by omega) (by omega)]
    exact add_le_add ih le_rfl

theorem terminal_allowance_sum (mode : TerminalMode) (m : ℕ) (hm : 3 ≤ m) :
    (∑ j ∈ range m, terminalAllowance mode j) ≤ 511/512 := by
  apply le_trans _ (ninthError_sum m)
  apply pair_change m hm
  · intro j h0 h2
    simp [terminalAllowance,h0,h2]
  · have zero : ninthError 0 = ((49:ℝ)/50)^3/(6*(99/200)) := rfl
    have two : ninthError 2 = ((49:ℝ)/50)^3/(6*(99/200)) := rfl
    cases mode <;> norm_num [terminalAllowance,outerAllowance,zero,two]

theorem terminal_block_moments (x m : ℕ) (hm : 12 ≤ m) (mode : TerminalMode)
    (outer : mode≠.full → (∑ p ∈ reversedScaleBlock x m 0, (p:ℝ)⁻¹) ≤ outerAllowance mode) :
    let Q := reversedScaleBlock x m
    let v := fun p : ℕ => (p:ℝ)⁻¹
    (∀ j < m, 0 < blockTrunc (Q j) v (2*terminalOrder mode j)) ∧
    (∑ j ∈ range m,
      (blockTrunc (Q j) v (2*terminalOrder mode j) - blockTrunc (Q j) v (2*terminalOrder mode j+1)) /
        blockTrunc (Q j) v (2*terminalOrder mode j) ≤ 511/512) := by
  let Q := reversedScaleBlock x m
  let v := fun p : ℕ => (p:ℝ)⁻¹
  have posit (j : ℕ) : 0 < blockTrunc (Q j) v (2*terminalOrder mode j) := by
    have low := scale_block_fifth x (m-1-j)
    have bound := (block_trunc_envelopes (Q j) v (fun p _ => reciprocal_unit_interval p)
      (terminalOrder mode j)).2
    exact lt_of_lt_of_le (by norm_num : (0:ℝ)<1/5) (low.trans bound)
  refine ⟨fun j _ => posit j, le_trans (sum_le_sum ?_) (terminal_allowance_sum mode m (by omega))⟩
  intro j hj
  by_cases thin : j=0 ∧ mode≠.full
  · obtain ⟨rfl, active⟩ := thin
    have rank : terminalOrder mode 0=0 := if_pos ⟨rfl,active⟩
    have threshold : terminalAllowance mode 0=outerAllowance mode := if_pos ⟨rfl,active⟩
    have noHits : blockTrunc (Q 0) v 0 = 1 := by simp [blockTrunc]
    have one := (trunc_one_two_exact (Q 0) v).1
    rw [rank,threshold]
    change (blockTrunc (Q 0) v 0-blockTrunc (Q 0) v 1)/blockTrunc (Q 0) v 0 ≤ outerAllowance mode
    calc _ = ∑ p ∈ Q 0, v p := by rw [noHits,one]; ring
         _ ≤ _ := outer active
  by_cases middle : j=2 ∧ mode=.middle
  · obtain ⟨rfl,rfl⟩ := middle
    have result := (large_block_quintic_loss x (m-1-2) (by omega)).2
    exact result
  · have rank : terminalOrder mode j = ninthOrder j := by simp only [terminalOrder,if_neg thin,if_neg middle]
    have threshold : terminalAllowance mode j=ninthError j :=
      by simp only [terminalAllowance,if_neg thin,if_neg middle]
    rw [rank,threshold]
    exact (ninth_per_block x m hm).2 j hj

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.terminal_allowance_sum
#print axioms Fleet687.Bonferroni.terminal_block_moments
