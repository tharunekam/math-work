module

public import W51PeriodTwoClock
public import W51PhaseMass35

@[expose] public section
namespace W51.CanonicalSparseLag

open Ruliology.CellularAutomata.Rule30PeriodTwoMass (wt)

/-- Arbitrarily long finite canonical R2.H2 instances have no black-clock
witness through seven times their actual initial black population plus 35. -/
theorem finite_rows_without_early_witness (M : Nat) :
    ∃ K Y, M≤K ∧ Y<2^K ∧ K=7*wt K Y+35 ∧ ∀ t, t≤K → ¬ Hit Y t := by
  obtain ⟨m,Y,large,fit,word,_,length⟩ := W51.PhaseTransfer.arbitrarily_late M
  have fits : Y<2^(2*m+2) :=
    Nat.lt_of_lt_of_le fit (Nat.pow_le_pow_right (by decide) (by omega))
  exact ⟨2*m+2,Y,by omega,fits,length,words_delay Y m word⟩

/-- Any universal coefficient-seven deadline for the canonical alternating
R2.H2 witness needs an additive constant of at least 36. -/
theorem necessary_deadline (d : Nat)
    (bound : ∀ K Y, Y<2^K → ∃ t, t≤7*wt K Y+d ∧ Hit Y t) : 36≤d := by
  obtain ⟨K,Y,_,fits,length,clear⟩ := finite_rows_without_early_witness 0
  obtain ⟨t,small,bad⟩ := bound K Y fits
  have beyond : K<t := by
    apply Nat.lt_of_not_ge
    intro le
    exact clear t le bad
  omega

#print axioms finite_rows_without_early_witness
#print axioms necessary_deadline
end W51.CanonicalSparseLag
