import Std
/-! Intersection restrictions for projected Steiner planes in a direction
packing. The cardinal hypotheses of the secant theorems are the incidences
described in the accompanying proof. The sign-vector theorem holds for all
finite binary vectors and uses no incidence assumptions. -/
namespace MO460505.ProjectionIntersections

/-- Through u in X outside Y, 2a+b common points lie on its six secants.
The parameter a counts secants with two common points. Each forces a
distinct mate for u in Y outside X. -/
theorem distinctProjectionBound (t a b c : Nat)
    (secants : a+b+c=6) (common : 2*a+b=t)
    (outsideMates : a+t≤13) : t≤9 := by omega

/-- At intersection nine, a point outside the common set lies on three or
four two-common-point secants. Four occurs precisely if it is on a triple
entirely outside the intersection in its own STS. -/
theorem ninePointInventory (a b c : Nat) (secants : a+b+c=6)
    (common : 2*a+b=9) :
    (a=3 ∧ b=3 ∧ c=0) ∨ (a=4 ∧ b=1 ∧ c=1) := by omega

/-- There can be at most one triple within the four points of X outside Y.
Summing the previous inventory gives all possible common-triple counts. -/
theorem ninePointTotals (outsideTriples doubles twoCommon commonTriples : Nat)
    (small : outsideTriples≤1) (excess : doubles=3*outsideTriples)
    (rows : twoCommon=12+doubles) (commonPairs : twoCommon+3*commonTriples=36) :
    (twoCommon=12 ∧ commonTriples=8) ∨ (twoCommon=15 ∧ commonTriples=7) := by omega

/-- From one point outside a proper subsystem of STS(13), the partners of
its points are distinct points outside that subsystem and the chosen point. -/
theorem smallSubsystem (s lines : Nat) (outside : 2*s+1≤13)
    (degrees : s=0 ∨ s%2=1) (pairs : s*(s-1)=6*lines) : s≤3 := by
  by_cases small : s≤3
  · exact small
  · have size : s=5 := by omega
    subst s
    change 20=6*lines at pairs
    omega

abbrev Bits := Bool × Bool × Bool

def eq1 (a b : Bool) : Nat := if a=b then 1 else 0

def ab (p : Bits) := eq1 p.1 p.2.1
def ac (p : Bits) := eq1 p.1 p.2.2
def bc (p : Bits) := eq1 p.2.1 p.2.2

theorem agreements (rows : List Bits) :
    rows.length ≤ (rows.map ab).sum + (rows.map ac).sum + (rows.map bc).sum := by
  induction rows with
  | nil => decide
  | cons p ps ih =>
    obtain ⟨x,y,z⟩ := p
    cases x <;> cases y <;> cases z <;>
      simp [ab,ac,bc,eq1] at * <;> omega

theorem threeSections (rows : List Bits) (hab : (rows.map ab).sum≤3)
    (hac : (rows.map ac).sum≤3) (hbc : (rows.map bc).sum≤3) :
    rows.length≤9 := by
  have h := agreements rows
  omega

/-- Each projection supports at most two signed sections. -/
theorem atLeastTwoSupports (rows : List Bits) (commonDirections : rows.length=13) :
    ¬ ((rows.map ab).sum≤3 ∧ (rows.map ac).sum≤3 ∧ (rows.map bc).sum≤3) := by
  rintro ⟨h₁,h₂,h₃⟩
  have h := threeSections rows h₁ h₂ h₃
  omega

#print axioms distinctProjectionBound
#print axioms ninePointInventory
#print axioms ninePointTotals
#print axioms smallSubsystem
#print axioms agreements
#print axioms threeSections
#print axioms atLeastTwoSupports
end MO460505.ProjectionIntersections
