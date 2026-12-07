prelude
import Init.Grind
import Init.GrindInstances
import Init.Omega
import Init.Data.Int.Lemmas
import Init.Data.List.Lemmas
import Init.TacticsExtra
open Lean Grind

namespace MO515077.TwoBallTerminal

/-- The two estimates may have their escaping mass on either ball. -/
theorem two_cluster_score (a b covered : Nat)
    (escape : 7*(a+b)+4*b ≤ 4*covered)
    (other : 11*a ≤ 4*covered) :
    121*(a+b) ≤ 60*covered := by
  have weighted := Nat.add_le_add (Nat.mul_le_mul_left 11 escape) (Nat.mul_le_mul_left 4 other)
  omega

theorem terminal_predecessor (m previous covered : Nat)
    (bound : 121*m ≤ 60*covered) (last : covered ≤ m+previous) :
    61*m ≤ 60*previous := by
  have paid := Nat.mul_le_mul_left 60 last
  omega

/-- The two signs of S cover both lifts above every occupied projective site. -/
theorem cusp_exposure (pairs singles covered : Nat)
    (baseline : 7*(2*pairs)+4*(2*pairs+2*singles) ≤ 4*covered) :
    11*(2*pairs+singles) ≤ 4*covered+3*singles := by omega

theorem even_lower_impossible (a b j : Int)
    (det_one : a*(-1-a)-b*(2*j)=1) : False := by
  obtain ⟨u,hu⟩ : ∃ u : Int, a=2*u ∨ a=2*u+1 := ⟨a/2, by omega⟩
  rcases hu with ha | ha
  · subst a
    have h : 2*(-u-2*u*u-b*j)=1 := by
      calc
        _ = (2*u)*(-1-2*u)-b*(2*j) := by grind
        _ = 1 := det_one
    omega
  · subst a
    have h : 2*(-2*u*u-3*u-1-b*j)=1 := by
      calc
        _ = (2*u+1)*(-1-(2*u+1))-b*(2*j) := by grind
        _ = 1 := det_one
    omega

theorem unit_lower_entry (a b c k : Int)
    (det_one : a*(-1-a)-b*c=1) (trace_increment : k*c=2) :
    c=1 ∨ c= -1 := by
  have hp : k.natAbs*c.natAbs=2 := by
    calc
      k.natAbs*c.natAbs = (k*c).natAbs := (Int.natAbs_mul k c).symm
      _ = (2 : Int).natAbs := congrArg Int.natAbs trace_increment
      _ = 2 := by decide
  have hdiv : c.natAbs ∣ 2 := ⟨k.natAbs, by simpa [Nat.mul_comm] using hp.symm⟩
  have hb : c.natAbs ≤ 2 := Nat.le_of_dvd (by decide) hdiv
  have ha : c=0 ∨ c=1 ∨ c= -1 ∨ c=2 ∨ c= -2 := by
    cases c <;> simp_all <;> omega
  rcases ha with h | h | h | h | h
  · subst c
    simp at trace_increment
  · exact Or.inl h
  · exact Or.inr h
  · subst c
    exact False.elim (even_lower_impossible a b 1 (by simpa using det_one))
  · subst c
    exact False.elim (even_lower_impossible a b (-1) (by simpa using det_one))

#print axioms two_cluster_score
#print axioms terminal_predecessor
#print axioms cusp_exposure
#print axioms even_lower_impossible
#print axioms unit_lower_entry

end MO515077.TwoBallTerminal
