import W51FixedPopulation
import W51SponsorTwoSidedSearch

/-! Nonempty frontiers at every horizon of one fixed budget yield a
single finite configuration in that same budget, including when each
observed frontier originally arose from a different configuration. -/
namespace W51.SponsorFixedBudget

open Ruliology.CellularAutomata
open Rule30PeriodTwoWidth13 (wtH wtH_le_total)
open W51.SponsorTwoSidedPopulation (Pass counts local_pass config finite)
open W51.SponsorTwoSidedSearch (frontier frontier_spec cone_floor)

theorem empty_iff (b : Nat → Bool) (M : Nat) :
    (∃ h, frontier b M h=[]) ↔ ∀ y, wtH y y≤M → ¬∀ h, Pass b y h := by
  constructor
  · rintro ⟨h,empty⟩ y budget all
    exact Nat.not_lt_of_ge (Nat.le_trans (wtH_le_total y h) budget) (cone_floor b M h empty y (all h))
  · intro no
    have closed : W51.FinitePopulation.Closed (Pass b) := fun _ _ _ le ok t small => ok t (by omega)
    obtain ⟨h,all⟩ := (W51.FixedPopulation.fixed_deadline counts closed (local_pass b) M).mp (by
      intro y forever
      have old := W51.FinitePopulation.monotone counts y y (2*y) (by omega)
      exact no y (Nat.le_trans old (forever y).2) (fun d => (forever d).1))
    refine ⟨h,List.eq_nil_iff_forall_not_mem.mpr fun y member => ?_⟩
    obtain ⟨_,valid,under⟩ := (frontier_spec b M h y).mp member
    exact Nat.not_lt_of_ge under (all y valid)

theorem survives_iff (b : Nat → Bool) (M : Nat) :
    (∀ h, frontier b M h≠[]) ↔ ∃ y, wtH y y≤M ∧ ∀ t, Rule30Realization.evol (config (b 0) y) t 0=b t := by
  classical
  constructor
  · intro present
    apply Classical.byContradiction
    intro absent
    have no : ∀ y, wtH y y≤M → ¬∀ h, Pass b y h := fun y bound all =>
      absent ⟨y,bound,fun t => all t t (Nat.le_refl t)⟩
    obtain ⟨h,gone⟩ := (empty_iff b M).mpr no
    exact present h gone
  · rintro ⟨y,weight,trace⟩ h empty
    exact (empty_iff b M).mp ⟨h,empty⟩ y weight (fun _ t _ => trace t)

#print axioms empty_iff
#print axioms survives_iff
end W51.SponsorFixedBudget
