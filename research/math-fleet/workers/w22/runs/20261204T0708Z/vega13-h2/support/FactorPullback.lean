import AffineEnergy

/-! Verified factorization B = G A, Q = Aᵀ B. Both integer products can be
cached and checked separately instead of repeatedly contracting four indices. -/
namespace W22Vega13.FactorPullback
open W22Vega13.AffineEnergy W22Vega13.QuadraticCertificate
open scoped BigOperators

def neighborTable {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) : Quadratic n := fun i q => ∑ j, if R i j then A j q else 0

def contract {n : ℕ} (A B : Quadratic n) : Quadratic n :=
  fun p q => ∑ i, A i p * B i q

theorem factor {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    pullback R A = contract A (neighborTable R A) := by
  funext p q
  unfold pullback sumMatrices contract neighborTable
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, outer]
  · simp only [if_neg h, mul_zero]

def fastMargin {n : ℕ} (D : ℕ) (Q : Quadratic n) : Quadratic n :=
  sub (scale (D^2) (outer (fun _ => 1) (fun _ => 1))) (scale 25 Q)

theorem valid {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (D : ℕ)
    (A B Q : Quadratic n)
    (hB : ∀ i j, B i j = neighborTable R A i j) (hQ : ∀ i j, Q i j = contract A B i j) :
    margin R D A = fastMargin D Q := by
  have hb : B = neighborTable R A := funext (fun i => funext (hB i))
  have hq : Q = contract A B := funext (fun i => funext (hQ i))
  rw [hq, hb, ← factor]
  rfl

#print axioms factor
#print axioms valid
end W22Vega13.FactorPullback
