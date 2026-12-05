module
prelude
public import Init

@[expose] public section
namespace Erdos41.CubicPriceVariation

/-- Numerator of the positive increase from a/i^3 to (a+g)/(i+1)^3,
over the common denominator i^3*(i+1)^3. -/
def numerator (i a g : Nat) := (a+g)*i^3-a*(i+1)^3

private theorem cube_step (i : Nat) : (i+1)^3=i^3+(3*i^2+3*i+1) := by
  simp only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

private theorem slope_bound (i : Nat) (positive : 1≤i) : 3*i^2+3*i+1≤7*i^2 := by
  have sq : i≤i^2 := by
    calc
      i=i*1 := by simp
      _≤i*i := Nat.mul_le_mul_left _ positive
      _=i^2 := by simp [Nat.pow_succ]
  omega

theorem large_gap (i a g D : Nat) (positive : 1≤i) (bounded : a≤D*i^3)
    (large : 14*D*i^2≤g) : g*i^3≤2*numerator i a g := by
  have debt : 2*(a*(3*i^2+3*i+1))≤g*i^3 := by
    calc
      _≤2*((D*i^3)*(7*i^2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul bounded (slope_bound i positive))
      _=(14*D*i^2)*i^3 := by
        rw [show (14:Nat)=2*7 from rfl]
        ac_rfl
      _≤g*i^3 := Nat.mul_le_mul_right _ large
  unfold numerator
  rw [Nat.add_mul,cube_step,Nat.mul_add]
  omega

/-- A gap above 56 D m^2 in the doubled rank block contributes at least
g/(16 m^3) to positive variation, stated with all denominators cleared. -/
theorem block (m i a g D : Nat) (positive : 1≤i) (inside : i+1≤2*m)
    (bounded : a≤D*i^3) (large : 56*D*m^2≤g) :
    (g*i^3)*(i+1)^3≤(16*m^3)*numerator i a g := by
  have sq : i^2≤(2*m)^2 := Nat.pow_le_pow_left (by omega) _
  have size : 14*D*i^2≤g := by
    calc
      _≤(14*D)*(2*m)^2 := Nat.mul_le_mul_left _ sq
      _=56*D*m^2 := by rw [Nat.mul_pow,show (56:Nat)=14*(2:Nat)^2 from rfl]; ac_rfl
      _≤g := large
  have raw:=large_gap i a g D positive bounded size
  have rhs : (2*numerator i a g)*(2*m)^3=(16*m^3)*numerator i a g := by
    rw [Nat.mul_pow,show (16:Nat)=2*(2:Nat)^3 from rfl]
    ac_rfl
  exact Nat.le_trans (Nat.mul_le_mul raw (Nat.pow_le_pow_left inside 3)) (Nat.le_of_eq rhs)

end Erdos41.CubicPriceVariation
#print axioms Erdos41.CubicPriceVariation.large_gap
#print axioms Erdos41.CubicPriceVariation.block
