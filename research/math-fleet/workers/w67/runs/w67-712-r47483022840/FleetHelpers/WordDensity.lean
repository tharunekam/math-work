prelude
import FleetHelpers.WordCoefficient

namespace FleetHelpers.WordSampling

theorem power_split (m a b : Nat) : m^(a+b)=m^a*m^b := by
  induction b with
  | zero => simp only [Nat.add_zero,Nat.pow_zero,Nat.mul_one]
  | succ b ih => simp only [Nat.add_succ,Nat.pow_succ,ih,Nat.mul_assoc]

theorem cancel_positive (k a b : Int) (hk : 0<k) (h : k*a≤k*b) : a≤b := by
  by_cases hab : a≤b
  · exact hab
  · have positive := Int.mul_pos hk (show 0<a-b by omega)
    rw [Int.mul_sub] at positive
    omega

/-- Cancel the common positive completion factor in the exact sampling identity. -/
theorem normalized {C : Type} (A : List C) (n j : Nat) (f : List C → Int) (B : Int)
    (nonempty : 0<A.length) (hj : j≤n)
    (ub : ∀ w, w.length=n → subscore j f w ≤ B) :
    binom n j*draw A j f ≤ ((A.length^j : Nat) : Int)*B := by
  have h := transfer_closed A n j f B hj ub
  have powers : A.length^n=A.length^(n-j)*A.length^j := by
    rw [← power_split]
    congr 1
    omega
  rw [powers,Int.natCast_mul] at h
  have positive : 0<((A.length^(n-j) : Nat) : Int) := by
    have hp : 0<A.length^(n-j) := Nat.pow_pos nonempty
    omega
  apply cancel_positive _ _ _ positive
  calc
    _ = binom n j*((A.length^(n-j) : Nat) : Int)*draw A j f := by
      rw [← Int.mul_assoc,Int.mul_comm ((A.length^(n-j) : Nat) : Int) (binom n j)]
    _ ≤ (((A.length^(n-j) : Nat) : Int)*((A.length^j : Nat) : Int))*B := h
    _ = _ := Int.mul_assoc _ _ _

/-- The sixteen-point ceiling bounds the independently sampled signed triple average. -/
theorem density16 {C : Type} (A : List C) (f : List C → Int)
    (nonempty : 0<A.length)
    (ub : ∀ w, w.length=16 → subscore 3 f w ≤ 312) :
    70*draw A 3 f ≤ 39*((A.length^3 : Nat) : Int) := by
  have h := normalized A 16 3 f 312 nonempty (by decide) ub
  rw [show binom 16 3=560 by decide +kernel] at h
  omega

/-- The hereditary 4096-point ceiling gives the exact rational density bound
785941363/1430607360 for every nonempty common-denominator alphabet. -/
theorem density4096 {C : Type} (A : List C) (f : List C → Int)
    (nonempty : 0<A.length)
    (ub : ∀ w, w.length=4096 → subscore 3 f w ≤ 6287530904) :
    1430607360*draw A 3 f ≤ 785941363*((A.length^3 : Nat) : Int) := by
  have h := normalized A 4096 3 f 6287530904 nonempty (by decide) ub
  rw [coefficient4096] at h
  omega

#print axioms normalized
#print axioms density16
#print axioms density4096
end FleetHelpers.WordSampling
