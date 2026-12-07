module
prelude
public import SignedSamplingRecurrence
public import Init.Data.AC

@[expose] public section
namespace Erdos41.SignedSamplingPositivity
open SignedSamplingRecurrence

private theorem step (p k K c u v : Int) (pp : 0≤p) (pu : 0≤u)
    (hit : 4*k*K≤p*p) (co : c≤k*K) (prior : p*u≤2*v) :
    p*v≤2*(p*v-c*u) := by
  have a := Int.mul_le_mul_of_nonneg_left prior pp
  have b := Int.mul_le_mul_of_nonneg_right hit pu
  have d := Int.mul_le_mul_of_nonneg_right co pu
  have small : 4*(c*u)≤2*(p*v) := by
    calc
      4*(c*u) ≤ 4*((k*K)*u) := Int.mul_le_mul_of_nonneg_left d (by decide)
      _ = (4*k*K)*u := by grind
      _ ≤ (p*p)*u := b
      _ = p*(p*u) := Int.mul_assoc _ _ _
      _ ≤ p*(2*v) := a
      _ = 2*(p*v) := by grind
  omega

/-- Signed draws without replacement retain at least half their original
bias per step throughout the square-bias range. -/
theorem ratio (xs : List Bool) (pp : 0≤bias xs) (r : Nat)
    (wide : 4*(r:Int)*(xs.length:Int)≤bias xs*bias xs) :
    0≤products xs r ∧ bias xs*products xs r≤2*products xs (r+1) := by
  induction r with
  | zero =>
    have z : products xs 0=1 := by cases xs <;> rfl
    have one : products xs 1=bias xs := by
      clear wide pp
      induction xs with
      | nil => rfl
      | cons a xs ih =>
        have q : products xs 0=1 := by cases xs <;> rfl
        simp [products,bias,q,ih,Int.add_comm]
    simp only [z,one,Int.mul_one]
    omega
  | succ j ih =>
    have K0 : (0:Int)≤xs.length := by omega
    have j0 : (0:Int)≤j := by omega
    have k0 : (0:Int)≤(j:Int)+1 := by omega
    have narrow : 4*(j:Int)*(xs.length:Int)≤bias xs*bias xs := by
      apply Int.le_trans _ wide
      apply Int.mul_le_mul_of_nonneg_right _ K0
      omega
    obtain ⟨old,s⟩ := ih narrow
    have pv := Int.mul_nonneg pp old
    have next : 0≤products xs (j+1) := by omega
    refine ⟨next,?_⟩
    rw [recurrence xs j]
    apply step (bias xs) ((j:Int)+1) (xs.length:Int) _ _ _ pp old
    · simpa only [Int.natCast_add,Int.natCast_one] using wide
    · apply Int.mul_le_mul_of_nonneg_left _ k0
      omega
    · exact s

theorem growth (xs : List Bool) (pp : 0≤bias xs) (r : Nat)
    (wide : 4*(r:Int)*(xs.length:Int)≤bias xs*bias xs) :
    (bias xs)^r≤(2:Int)^r*products xs r := by
  induction r with
  | zero => cases xs <;> simp [products]
  | succ j ih =>
    have K0 : (0:Int)≤xs.length := by omega
    have narrow : 4*(j:Int)*(xs.length:Int)≤bias xs*bias xs := by
      apply Int.le_trans _ wide
      apply Int.mul_le_mul_of_nonneg_right _ K0
      omega
    have first := Int.mul_le_mul_of_nonneg_right (ih narrow) pp
    have next := (ratio xs pp j narrow).2
    have pos : 0≤(2:Int)^j := Int.pow_nonneg (by decide)
    calc
      (bias xs)^(j+1) = (bias xs)^j*bias xs := Int.pow_succ _ _
      _ ≤ ((2:Int)^j*products xs j)*bias xs := first
      _ = (2:Int)^j*(bias xs*products xs j) := by ac_rfl
      _ ≤ (2:Int)^j*(2*products xs (j+1)) := Int.mul_le_mul_of_nonneg_left next pos
      _ = (2:Int)^(j+1)*products xs (j+1) := by rw [Int.pow_succ]; ac_rfl

end Erdos41.SignedSamplingPositivity
#print axioms Erdos41.SignedSamplingPositivity.ratio
#print axioms Erdos41.SignedSamplingPositivity.growth
