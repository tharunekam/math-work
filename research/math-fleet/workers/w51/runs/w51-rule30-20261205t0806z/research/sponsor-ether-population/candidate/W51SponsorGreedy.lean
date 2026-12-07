import W51SponsorMinimumMass
import W51SponsorEasternSavings

/-! A white outermost eastern cell weakly minimizes the cost of the next
extension of every initial eastern initialPrefix. The always-white choice can
nevertheless cost strictly more over a longer trace. -/
namespace W51.SponsorGreedy

open Ruliology.CellularAutomata
open Rule30PeriodTwoSideways (Psi glue)
open W51.SponsorSidewaysMass (pairedMass)
open W51.SponsorMinimumMass (minimum best optimal increment)
open W51.SponsorRightOnly (same_cost)

def whiteAfter (R : Nat → Bool) (h j : Nat) := if j≤h then R j else false

theorem cheapest_extension (R S : Nat → Bool) (h : Nat)
    (same : ∀ j, 1≤j → j≤h → R j=S j) : pairedMass (whiteAfter R h) (h+1)≤pairedMass S (h+1) := by
  have initialPrefix (j : Nat) (one : 1≤j) (le : j≤h) : whiteAfter R h j=S j := by
    simpa only [whiteAfter,ite_eq_left le] using same j one le
  cases endbit : S (h+1) with
  | false =>
    apply Nat.le_of_eq
    apply same_cost
    intro j one within
    by_cases last : j=h+1
    · subst j; simp [whiteAfter,endbit,show ¬h+1≤h by omega]
    · exact initialPrefix j one (by omega)
  | true =>
    rw [increment,increment,same_cost _ _ _ initialPrefix,endbit]
    have off : whiteAfter R h (h+1)=false := by simp [whiteAfter,show ¬h+1≤h by omega]
    rw [off]
    cases Psi (whiteAfter R h) (h+1) <;> cases Psi S (h+1) <;> simp <;> omega

theorem optimal_white_end (h : Nat) : ∃ R, R (h+1)=false ∧
    (∀ j, h<j → R j=false) ∧ pairedMass R (h+1)=minimum (h+1) := by
  let S := best (h+1)
  let R := whiteAfter S h
  have off (j : Nat) (late : h<j) : R j=false := by simp [R,whiteAfter,show ¬j≤h by omega]
  exact ⟨R,off _ (by omega),off,Nat.le_antisymm
    (cheapest_extension S S h (fun _ _ _ => rfl)) (optimal _ R)⟩

end W51.SponsorGreedy
#print axioms W51.SponsorGreedy.cheapest_extension
#print axioms W51.SponsorGreedy.optimal_white_end
