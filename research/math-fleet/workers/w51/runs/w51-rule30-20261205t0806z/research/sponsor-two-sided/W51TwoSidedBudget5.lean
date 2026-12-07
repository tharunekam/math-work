import W51SponsorTwoSidedOrbit

/-! Sharp alternating-center survival at exterior population budget 5.
The radius of the initial support is unrestricted. -/
namespace W51.TwoSidedBudget5

open Ruliology.CellularAutomata
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoWidth13 (wtH)
open W51.SponsorTwoSidedPopulation (Pass)
open W51.SponsorTwoSidedOrbit (mask)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem empty_level : W51.SponsorTwoSidedSearch.frontier altCol 5 10=[] := by decide +kernel

theorem witness : Pass altCol 70661 9 ∧ wtH 18 70661=5 := by
  exact ⟨(W51.SponsorTwoSidedPacked.agrees_iff _ _ _).mp (by decide +kernel),by decide +kernel⟩

theorem physical_floor (x : Int → Bool)
    (alt : ∀ t, t≤10 → Rule30Realization.evol x t 0=altCol t) :
    6≤wtH 20 (mask x 10) := W51.SponsorTwoSidedOrbit.physical_floor _ _ _ empty_level x alt

theorem singleton_floor (T : Nat) (alt : ∀ t, t≤10 → Rule30Prize.center (T+t)=altCol t) :
    6≤wtH 20 (mask (Rule30Jen.cell T) 10) := W51.SponsorTwoSidedOrbit.singleton_floor T _ _ _ empty_level alt

#print axioms empty_level
#print axioms witness
#print axioms physical_floor
#print axioms singleton_floor
end W51.TwoSidedBudget5
