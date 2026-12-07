import W51SponsorFiniteGap
import W51SponsorEtherCost

/-! Explicit spatial population from a repeated temporal clock. We combine
the sponsor's zero-run localization and quantitative Jen clock (David
Condrey's finite-window form) by truncating at the *start* of a proposed
gap. The truncate depth then cancels out of the clock inequality. -/
namespace W51.SponsorClockPopulation

open Ruliology.CellularAutomata
open Rule30ZeroBoundary (zrow truncate truncate_fin zero_run_local last_black jen_clock)
open Rule30PeriodTwoSideways (Psi u Psi_inX Psi_free glue)
open Rule30PeriodTwoCoupled (altCol)
open W51.SponsorEtherCost (pop)

theorem wall_period (R : Nat → Bool) (T p : Nat) (clock : ∀ s, T≤s → u R (s+p)=u R s) :
    ∀ t, 2*T≤t → zrow (Psi R) (t+2*p) 1=zrow (Psi R) t 1 := by
  intro t late
  obtain ⟨s,rfl|rfl⟩ : ∃ s, t=2*s ∨ t=2*s+1 := ⟨t/2,by omega⟩
  · rw [show 2*s+2*p=2*(s+p) by omega,Psi_inX R (s+p),Psi_inX R s]
  · rw [show 2*s+1+2*p=2*(s+p)+1 by omega,Psi_free,Psi_free]
    exact congrArg (!·) (clock s (by omega))

#print axioms wall_period

theorem gate_gap (R : Nat → Bool) (T p : Nat) (positive : 0<p)
    (clock : ∀ s, T≤s → u R (s+p)=u R s) (d : Nat) :
    ∃ j, d<j ∧ j≤d+4*(T+p) ∧ Psi R j=true := by
  have result := finite_gap (Psi R) d (2*T) (2*p) (by omega) (Psi_inX R 0)
    (fun t late _ => wall_period R T p clock t late)
  simpa only [show 2*(2*T+2*p)=4*(T+p) by omega] using result

#print axioms gate_gap
end W51.SponsorClockPopulation
