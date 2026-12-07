import Ruliology.CellularAutomata.Rule30ZeroBoundary

/-! A spatial bound from the sponsor's zero-run localization and quantitative
Jen clock. Truncating at the start of a proposed gap cancels its depth. -/
namespace W51.SponsorClockPopulation
open Ruliology.CellularAutomata.Rule30ZeroBoundary (zrow truncate truncate_fin zero_run_local last_black jen_clock)

set_option maxHeartbeats 30000 in
theorem finite_gap (L : Nat → Bool) (d T P : Nat) (positive : 0<P) (first : L 1=true)
    (clock : ∀ t, T≤t → t+P<d+2*(T+P) → zrow L (t+P) 1=zrow L t 1) :
    ∃ j, d<j ∧ j≤d+2*(T+P) ∧ L j=true := by
  by_cases start : d=0
  · exact ⟨1,by omega,by omega,first⟩
  apply Classical.byContradiction
  intro empty
  have gap (j : Nat) (lo : d<j) (hi : j≤d+2*(T+P)) : L j=false := by
    cases bit : L j with
    | false => rfl
    | true => exact False.elim (empty ⟨j,lo,hi,bit⟩)
  have copied := zero_run_local (L:=L) (d:=d) (n:=2*(T+P)) gap
  have root : truncate L d 1=true := by simp [truncate, first, show 1≤d by omega]
  obtain ⟨m,one,black,tail⟩ := last_black root d (truncate_fin L d)
  have small : m≤d := by
    apply Nat.le_of_not_lt
    intro larger
    have white := truncate_fin L d m (by omega)
    rw [black] at white
    contradiction
  have bound := jen_clock one black tail (T:=T) (P:=P) (ℓ:=T+d+2*P-1) positive (by
    intro t late inside
    rw [←copied (t+P) (by omega),←copied t (by omega)]
    exact clock t late (by omega))
  omega

#print axioms finite_gap
end W51.SponsorClockPopulation
