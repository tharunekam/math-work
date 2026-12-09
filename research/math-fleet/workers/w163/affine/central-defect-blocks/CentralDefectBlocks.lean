import Mathlib

namespace W163.CentralDefectBlocks

theorem kernelIsotropic {X Y A : Type*} [AddCommGroup A]
    (B : X → X → Y) (f : X → Y → A)
    (h : ∀ x y z, f x (B y z) + f y (B z x) + f z (B x y) = 0)
    (x y z : X) (hy : ∀ d, f y d = 0) (hz : ∀ d, f z d = 0) :
    f x (B y z) = 0 := by
  simpa [hy, hz] using h x y z

theorem crossRelation {X Y A : Type*} [AddCommGroup A]
    (B : X → X → Y) (f : X → Y → A)
    (h : ∀ x y z, f x (B y z) + f y (B z x) + f z (B x y) = 0)
    (x y z : X) (hz : ∀ d, f z d = 0) :
    f x (B y z) = -f y (B z x) := by
  have hh := h x y z
  rw [hz, add_zero] at hh
  calc
    f x (B y z) = (f x (B y z) + f y (B z x)) - f y (B z x) := by abel
    _ = -f y (B z x) := by rw [hh]; simp

theorem defectCentralBase {R : Type*} [Ring R] (p e : R)
    (h : e * ((p+e)*(p+e)-(p+e)) = ((p+e)*(p+e)-(p+e)) * e) :
    p * ((p+e)*(p+e)-(p+e)) = ((p+e)*(p+e)-(p+e)) * p := by
  let d := (p+e)*(p+e)-(p+e)
  change e*d = d*e at h
  change p*d = d*p
  have hc : (p+e)*d = d*(p+e) := by dsimp [d]; noncomm_ring
  rw [add_mul, mul_add, h] at hc
  exact add_right_cancel hc

theorem weightedBudget {I J : Type*} (s : Finset I) (t : Finset J)
    (a : I → J → ℕ) (w : I → ℕ) (r : J → ℕ) (n c : ℕ)
    (hrow : ∀ i ∈ s, n * w i ≤ c * (∑ j ∈ t, a i j))
    (hcol : ∀ j ∈ t, (∑ i ∈ s, a i j) ≤ r j) :
    n * (∑ i ∈ s, w i) ≤ c * (∑ j ∈ t, r j) := by
  classical
  calc
    n * (∑ i ∈ s, w i) = ∑ i ∈ s, n * w i := by rw [Finset.mul_sum]
    _ ≤ ∑ i ∈ s, c * (∑ j ∈ t, a i j) := Finset.sum_le_sum hrow
    _ = c * (∑ i ∈ s, ∑ j ∈ t, a i j) := by rw [Finset.mul_sum]
    _ = c * (∑ j ∈ t, ∑ i ∈ s, a i j) := by rw [Finset.sum_comm]
    _ ≤ c * (∑ j ∈ t, r j) := Nat.mul_le_mul_left _ (Finset.sum_le_sum hcol)

theorem denseIntersection (N d z k : ℕ) (h₁ : N ≤ 4*z)
    (h₂ : d+z ≤ N+k) : 4*d ≤ 3*N+4*k := by omega

#print axioms kernelIsotropic
#print axioms crossRelation
#print axioms defectCentralBase
#print axioms weightedBudget
#print axioms denseIntersection

end W163.CentralDefectBlocks
