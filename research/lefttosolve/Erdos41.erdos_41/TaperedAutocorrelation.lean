module
prelude
public import Init.Omega
public import Init.Data.Nat.Lemmas

@[expose] public section
namespace Erdos41.TaperedAutocorrelation

/-- Intersection length of the integer intervals [d,d+m) and [a,a+m). -/
def overlap (m d a : Nat) : Nat := min (d+m) (a+m) - max d a

private theorem boundary (m d a : Nat) :
    overlap m d (a+m) + 2*(a+m-d) = (a-d)+(a+m+m-d) := by
  unfold overlap
  omega

private theorem zero (m d : Nat) : overlap m d 0=m-d := by
  unfold overlap
  omega

/-- Direct ordered block-pair overlap for heights (12,8,5,3).
The four coefficients sum products of heights at equal block lag. -/
def direct (m d : Nat) : Nat :=
  (12*12+8*8+5*5+3*3)*overlap m d 0+
  (12*8+8*5+5*3)*overlap m d m+
  (12*5+8*3)*overlap m d (2*m)+
  (12*3)*overlap m d (3*m)

/-- The identity for all integer block widths and all absolute lags.
Dividing by the square of the total mass gives the normalized kernel. -/
theorem four_blocks (m d : Nat) :
    direct m d = 24*(m-d)+19*(2*m-d)+12*(3*m-d)+36*(4*m-d) := by
  have h1 : overlap m d m+2*(m-d)=2*m-d := by simpa [Nat.two_mul] using boundary m d 0
  have h2 : overlap m d (2*m)+2*(2*m-d)=(m-d)+(3*m-d) := by
    have e := boundary m d m
    have e2 : m+m=2*m := by omega
    have e3 : m+m+m=3*m := by omega
    rw [e3,e2] at e
    exact e
  have h3 : overlap m d (3*m)+2*(3*m-d)=(2*m-d)+(4*m-d) := by
    have e := boundary m d (2*m)
    have e3 : 2*m+m=3*m := by omega
    have e4 : 2*m+m+m=4*m := by omega
    rw [e4,e3] at e
    exact e
  unfold direct
  rw [zero]
  omega

/-- The positive normalized triangular mixture sums to one. -/
theorem normalized : 24*1^2+19*2^2+12*3^2+36*4^2=(12+8+5+3 : Nat)^2 := by decide

end Erdos41.TaperedAutocorrelation

#print axioms Erdos41.TaperedAutocorrelation.four_blocks
#print axioms Erdos41.TaperedAutocorrelation.normalized
