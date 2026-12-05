module
prelude
public import Init

@[expose] public section
namespace Erdos41.CubicSlopeDrift

private theorem cube_step (i : Nat) : (i+1)^3=i^3+(3*i^2+3*i+1) := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

private theorem drift (i : Nat) (positive : 1≤i) : 3*i^2+3*i+1≤7*i^2 := by
  have sq : i≤i^2 := by
    calc
      i=i*1 := by simp
      _≤i*i := Nat.mul_le_mul_left _ positive
      _=i^2 := by simp [Nat.pow_succ]
  omega

def common (i : Nat) := i^2*(i+1)^3
def gapNum (i g : Nat) : Int := (g*(i+1)^3:Nat)
def slopeNum (i a g : Nat) : Int := (((a+g)*i^3:Nat):Int)-((a*(i+1)^3:Nat):Int)

/-- The normalized consecutive gap minus the logarithmic slope of
a/i^3 uses the next height alone. Denominators are cleared exactly. -/
theorem identity (i a g : Nat) : gapNum i g-slopeNum i a g=
    ((a+g)*(3*i^2+3*i+1):Nat) := by
  have law : g*(i+1)^3+a*(i+1)^3=(a+g)*i^3+(a+g)*(3*i^2+3*i+1) := by
    calc
      _=(a+g)*(i+1)^3 := by rw [Nat.add_mul,Nat.add_comm]
      _=_ := by rw [cube_step,Nat.mul_add]
  simp only [gapNum,slopeNum]
  omega

/-- At every positive rank the two normalized observables differ by
at most 7D, even if the underlying gap is of macroscopic size. -/
theorem bound (i a g D : Nat) (positive : 1≤i) (cap : a+g≤D*(i+1)^3) :
    0≤gapNum i g-slopeNum i a g ∧
      gapNum i g-slopeNum i a g≤(7*D*common i:Nat) := by
  rw [identity]
  constructor
  · exact Int.natCast_nonneg _
  · have h:=Nat.mul_le_mul cap (drift i positive)
    have eq : (D*(i+1)^3)*(7*i^2)=7*D*common i := by unfold common; ac_rfl
    exact Int.ofNat_le.mpr (eq ▸ h)

end Erdos41.CubicSlopeDrift
#print axioms Erdos41.CubicSlopeDrift.identity
#print axioms Erdos41.CubicSlopeDrift.bound
