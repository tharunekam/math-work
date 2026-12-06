import W51SponsorTwoSidedOrbit

/-! Sharp alternating-center survival at exterior population budget 4.
The radius of the initial support is unrestricted. -/
namespace W51.TwoSidedBudget4

open Ruliology.CellularAutomata
open Rule30PeriodTwoCoupled (altCol)
open Rule30PeriodTwoWidth13 (wtH)
open W51.SponsorTwoSidedPopulation (Pass)
open W51.SponsorTwoSidedOrbit (mask)

set_option maxRecDepth 32768
set_option maxHeartbeats 0

theorem empty_level : W51.SponsorTwoSidedSearch.frontier altCol 4 9=[] := by decide +kernel

theorem witness : Pass altCol 5125 8 ∧ wtH 16 5125=4 := by
  exact ⟨(W51.SponsorTwoSidedPacked.agrees_iff _ _ _).mp (by decide +kernel),by decide +kernel⟩

theorem physical_floor (x : Int → Bool)
    (alt : ∀ t, t≤9 → Rule30Realization.evol x t 0=altCol t) :
    5≤wtH 18 (mask x 9) := W51.SponsorTwoSidedOrbit.physical_floor _ _ _ empty_level x alt

theorem singleton_floor (T : Nat) (alt : ∀ t, t≤9 → Rule30Prize.center (T+t)=altCol t) :
    5≤wtH 18 (mask (Rule30Jen.cell T) 9) := W51.SponsorTwoSidedOrbit.singleton_floor T _ _ _ empty_level alt

#print axioms empty_level
#print axioms witness
#print axioms physical_floor
#print axioms singleton_floor
end W51.TwoSidedBudget4
