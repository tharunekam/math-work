import W51SponsorTraceInclusion
import W51SponsorTrapDistinct
import Ruliology.CellularAutomata.Rule30GateTrapLift

/-! The published 18-column exclusion separates physical trace growth
from the sponsor's 16-column window automaton. -/
namespace W51.SponsorPhysicalEntropy

open Ruliology.CellularAutomata
open Rule30GateTrapWords (Reads)
open W51.SponsorTrapProduct (pattern words)

theorem physical_inclusion (R : Nat → Bool) (t s n : Nat) (odd : t%2=1)
    (entered : Rule30GateTrap.win R t ∈ Rule30GateTrap.trap) (late : t≤2*s+1) :
    samples R s n ∈ words 0 n :=
  inclusion_of_avoidance R t s n odd entered late fun j =>
    Rule30GateTrapLift.no_3535353_of_entry R odd entered (s+j) (by omega)

/-- Different sample words can come from different half-rows, entry epochs and offsets. -/
def Physical (n : Nat) (w : List Bool) := ∃ (R : Nat → Bool) (t s : Nat),
    t%2=1 ∧ Rule30GateTrap.win R t ∈ Rule30GateTrap.trap ∧ t≤2*s+1 ∧ w=samples R s n

theorem subset_physical (n : Nat) (L : List (List Bool)) (physical : ∀ w∈L, Physical n w) :
    L ⊆ words 0 n := by
  intro w hw
  obtain ⟨R,t,s,odd,entered,late,rfl⟩ := physical w hw
  exact physical_inclusion R t s n odd entered late

theorem physical_upper (n : Nat) (L : List (List Bool)) (unique : L.Nodup)
    (physical : ∀ w∈L, Physical n w) :
    58386*L.length*76^n ≤ 1000000*83^n :=
  upper_of_subset n L unique (subset_physical n L physical)

theorem separated (n : Nat) (L : List (List Bool)) (unique : L.Nodup)
    (physical : ∀ w∈L, Physical n w) :
    58386*L.length*2660^n ≤ 1000000*(Rule30GateTrap.trapDfaWords 0 n).length*2656^n :=
  separated_of_subset n L unique (subset_physical n L physical)

theorem halving (k n : Nat) (enough : 1888+461*k≤n) (L : List (List Bool))
    (unique : L.Nodup) (physical : ∀ w∈L, Physical n w) :
    2^k*L.length ≤ (Rule30GateTrap.trapDfaWords 0 n).length :=
  halving_of_subset k n enough L unique (subset_physical n L physical)

noncomputable def realizableWords (n : Nat) : List (List Bool) := by
  classical
  exact (Rule30GateTrap.trapDfaWords 0 n).filter (fun w => decide (Physical n w))

theorem realizable_spec (n : Nat) (w : List Bool) : w∈realizableWords n ↔ Physical n w := by
  classical
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    refine List.mem_filter.mpr ⟨?_,decide_eq_true h⟩
    obtain ⟨R,t,s,odd,entered,late,rfl⟩ := h
    exact (Rule30GateTrap.mem_trapDfaWords_iff n _ _).mpr
      ⟨by simp [samples],Rule30GateTrap.trap_u_accepted_by_trapDfa R odd entered late n⟩

theorem exact_physical_density (k n : Nat) (enough : 1888+461*k≤n) :
    2^k*(realizableWords n).length ≤ (Rule30GateTrap.trapDfaWords 0 n).length := by
  classical
  apply halving k n enough (realizableWords n)
  · exact (W51.SponsorTrapDistinct.original_nodup n 0).filter _
  · exact fun w hw => (realizable_spec n w).mp hw

#print axioms realizable_spec
#print axioms exact_physical_density

#print axioms subset_physical
#print axioms halving
#print axioms physical_inclusion
#print axioms physical_upper
#print axioms separated
end W51.SponsorPhysicalEntropy
