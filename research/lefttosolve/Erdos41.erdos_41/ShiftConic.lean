module
prelude
public import Init.Omega
public import Init.RCases
public import Init.Data.Int.Lemmas

@[expose] public section
namespace Erdos41.CompressedShiftMoments

def quad (a b c : Int) := a*a-2*b*b+2*(c*c+(c+1)*(c+1))
def cube (a b c : Int) := a*a*a-2*b*b*b+2*(c*c*c+(c+1)*(c+1)*(c+1))

private theorem square_nonnegative (x : Int) : 0≤x*x := by
  rcases Int.le_total 0 x with h|h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

private theorem square_four (x : Int) (lo : x≤ -2 ∨ 2≤x) : 4≤x*x := by
  rcases lo with h|h
  · have bound := Int.mul_self_le_mul_self (a:=2) (b:= -x) (by decide) (by omega)
    rw [Int.neg_mul_neg] at bound
    omega
  · exact Int.mul_self_le_mul_self (by decide) h

/-- The integer conic left by the third moment has zero displacement. -/
theorem conic {d k : Int} (eq : d*d+2*(k*k)=4) : k=0 := by
  have dn := square_nonnegative d
  have kn := square_nonnegative k
  have small : -1≤k ∧ k≤1 := by
    rcases Classical.em (k≤ -2 ∨ 2≤k) with e|e
    · have bound := square_four k e; omega
    · omega
  rcases (show k= -1 ∨ k=0 ∨ k=1 by omega) with e|e|e
  · subst k
    have no : ¬(d≤ -2 ∨ 2≤d) := by intro h; have bound := square_four d h; omega
    rcases (show d= -1 ∨ d=0 ∨ d=1 by omega) with f|f|f <;> subst d <;> omega
  · exact e
  · subst k
    have no : ¬(d≤ -2 ∨ 2≤d) := by intro h; have bound := square_four d h; omega
    rcases (show d= -1 ∨ d=0 ∨ d=1 by omega) with f|f|f <;> subst d <;> omega


end Erdos41.CompressedShiftMoments
#print axioms Erdos41.CompressedShiftMoments.conic
