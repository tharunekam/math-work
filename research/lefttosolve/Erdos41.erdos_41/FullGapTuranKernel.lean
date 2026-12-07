module
prelude
public import ListTripleBridge
public import Init.Grind
public import Init.Grind.Ordered.Int
public import Init.GrindInstances.Ring.Int

@[expose] public section
namespace Erdos41.FullGapTuranKernel

/-- An old displacement cannot be obtained from two proper gaps in
disjoint endpoint bins. No restriction is placed on the old endpoints. -/
theorem cross_zero {P : Nat → Prop} (hP : ListTripleBridge.Unique P)
    {a b c d p q : Nat} (ha : P a) (hb : P b) (hc : P c) (hd : P d) (hp : P p) (hq : P q)
    (ab : a≠b) (cd : c≠d) (ad : a≠d) (cb : c≠b) (pq : p≠q) :
    a+c+q≠b+d+p := by
  intro eq
  have perm := hP [a,c,q] [b,d,p]
    (by intro x h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> assumption)
    (by intro x h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
        rcases h with rfl|rfl|rfl <;> assumption)
    rfl rfl (by simp only [List.sum_cons,List.sum_nil,Nat.add_zero]; omega)
  have left := perm.mem_iff.mp (show a∈[a,c,q] from .head _)
  have right := perm.mem_iff.mp (show c∈[a,c,q] from .tail _ (.head _))
  have pin := perm.mem_iff.mpr (show b∈[b,d,p] from .head _)
  simp only [List.mem_cons,List.not_mem_nil,or_false] at left right pin
  have pin2 := perm.mem_iff.mpr (show d∈[b,d,p] from .tail _ (.head _))
  simp only [List.mem_cons,List.not_mem_nil,or_false] at pin2
  omega

/-- Subtracting twice the constant n in a single squared, centered
difference polynomial gives the precise native coefficient. -/
theorem self_count (n : Int) : (4*n-4)-2*n=2*(n-2) := by omega

/-- Numerator identities for the rational two-coordinate certificate.
With denominator M²+t² these say norm² = imaginary part and
t times norm² = M times the real part. -/
theorem rational_phase (M t : Int) :
    (M*t)^2+(M^2)^2 = M^2*(M^2+t^2) ∧ t*M^2=M*(M*t) := by
  constructor <;> grind

/-- Scaled exact Delsarte product estimate. The peak and mass conditions
below have no division: 4*peak ≥S², mean ≤3*S. -/
theorem extremal_product {S peak mean Q T : Nat} (pos : 0<S)
    (high : S^2 ≤ 4*peak) (small : mean ≤ 3*S)
    (dual : T*peak ≤ Q*mean) : T*S ≤ 12*Q := by
  have a := Nat.mul_le_mul_left T high
  have b := Nat.mul_le_mul_left 4 dual
  have c := Nat.mul_le_mul_left (4*Q) small
  have e1 : T*(S^2)=(T*S)*S := by simp [Nat.pow_succ, Nat.mul_assoc]
  have e2 : T*(4*peak)=4*(T*peak) := by simp [Nat.mul_left_comm]
  have e3 : 4*(Q*mean)=(4*Q)*mean := (Nat.mul_assoc _ _ _).symm
  have e4 : (4*Q)*(3*S)=(12*Q)*S := by
    rw [show 12=4*3 by decide]
    simp only [Nat.mul_assoc, Nat.mul_left_comm]
  exact Nat.le_of_mul_le_mul_right (show (T*S)*S ≤ (12*Q)*S by omega) (by omega)

end Erdos41.FullGapTuranKernel
