import Std

namespace MO515077.FourMarkDerivative

/-- Number of vertices of the pure pair and the mate pair at radius r
which have a rotation neighbor at radius r-1.  We index by the lower
radius j, thus r=j+1. -/
def rotationUpper (p q b j : Nat) : Int :=
  (if p=j+1 ∧ b=j then 1 else 0) +
  (if q=j+1 ∧ b=j then 1 else 0) +
  (if b=j+1 ∧ (p=j ∨ q=j) then 2 else 0)

/-- Number of their lower signed rotation targets. -/
def rotationLower (p q b j : Nat) : Int :=
  (if p=j ∧ b=j+1 then 1 else 0) +
  (if q=j ∧ b=j+1 then 1 else 0) +
  (if b=j ∧ (p=j+1 ∨ q=j+1) then 2 else 0)

theorem equal_fibers (p b j : Nat) :
    rotationLower p p b j = rotationUpper p p b j := by
  unfold rotationLower rotationUpper
  grind

theorem gap_one (p j : Nat) :
    rotationLower p (p+1) p j - rotationUpper p (p+1) p j =
      (if p+1=j+1 then 1 else 0) := by
  unfold rotationLower rotationUpper
  grind

theorem gap_two (p j : Nat) :
    rotationLower p (p+2) (p+1) j - rotationUpper p (p+2) (p+1) j =
      (if p+2=j+1 then 1 else 0) - (if p+2=j+2 then 1 else 0) := by
  unfold rotationLower rotationUpper
  grind

theorem total_derivative {upper lower rotUpper rotLower c0 c1 c2 unused s t : Int}
    (cu : upper = rotUpper+c0+c1+c2)
    (cl : lower = rotLower+c1+2*c2+unused) (rotation : rotLower-rotUpper=s-t) :
    lower-upper=unused+c2-c0+s-t := by omega

theorem terminal_nonrise {upper lower c0 c2 unused s : Int}
    (count : lower-upper=unused+c2-c0+s) (nonneg : 0≤unused)
    (criterion : c0≤c2+s) : upper≤lower := by omega

#print axioms equal_fibers
#print axioms gap_one
#print axioms gap_two
#print axioms total_derivative
#print axioms terminal_nonrise
end MO515077.FourMarkDerivative
