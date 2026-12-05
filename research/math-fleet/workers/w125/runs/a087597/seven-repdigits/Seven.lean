import SixNine
import SharpFamily

namespace A087597.W125.TerminalDigits

private theorem sharp_difference_eq (n : Nat) : A087597.SharpFamily.decimalDifference n=difference n := by
  rw [A087597.SharpFamily.decimalDifference.eq_def,difference.eq_def]
  by_cases hs : n<10
  · simp [hs]
  · simp only [if_neg hs,dif_neg hs]
    rw [sharp_difference_eq (n/10)]
    change ((↑(n%10):Int)-↑(n/10%10)).natAbs + 10*difference (n/10) =
      ((n%10 - n/10%10) + (n/10%10 - n%10)) + 10*difference (n/10)
    omega
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

private theorem rep_three (k : Nat) : 3*rep 3 k+1=10^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [rep,Nat.pow_succ]; omega

theorem three_complete (k : Nat) (hk : 0<k) :
    (∃ j, difference (tri (rep 3 k))=tri j) ↔ k=1 ∨ k=2 := by
  have h:=A087597.SharpFamily.classify_sharp_family k hk
  dsimp only at h
  have hi : (10^k-1)/3=rep 3 k := by have := rep_three k; omega
  simpa only [hi,sharp_difference_eq,tri] using h

/-- Complete classification at every positive length for the seven elementary digits. -/
theorem seven_complete (d k : Nat) (hd : d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 ∨ d=7 ∨ d=9)
    (hk : 0<k) :
    (∃ j, difference (tri (rep d k))=tri j) ↔
      (k=1 ∧ d≠5) ∨ (k=2 ∧ (d=3 ∨ d=6)) := by
  rcases hd with e|e|e|e|e|e|e <;> subst d
  · rw [four_complete 2 k (by decide) hk]; omega
  · rw [three_complete k hk]; omega
  · rw [four_complete 4 k (by decide) hk]; omega
  · rw [four_complete 5 k (by decide) hk]; omega
  · rw [six_complete k hk]; omega
  · rw [four_complete 7 k (by decide) hk]; omega
  · rw [nine_complete k hk]; omega

#print axioms three_complete
#print axioms seven_complete
end A087597.W125.TerminalDigits
