import Tensor

namespace W01Tensor
abbrev Box := Matrix (Fin 4) (Fin 4) ℤ

/-- An integer vector on the 4-by-4 grid, laid out as a matrix. -/
def A (x : Box × Box) : Box := P * x.1 + x.2 * Q.transpose
def C (z : Box) : Box × Box := (z * Q.transpose, -(P * z))
def S (z : Box) : Box × Box := (P.transpose * z, -(z * Q))
def T (x : Box × Box) : Box := -(x.1 * Q) - P.transpose * x.2

set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

private theorem ppt : P * P.transpose = (4 : Box) := by decide
private theorem ptp : P.transpose * P = (4 : Box) := by decide
private theorem qqt : Q * Q.transpose = (3 : Box) := by decide
private theorem qtq : Q.transpose * Q = (3 : Box) := by decide

theorem AC (z : Box) : A (C z) = 0 := by
  simp [A, C, mul_assoc]

theorem AS (z : Box) : A (S z) = z := by
  change P * (P.transpose * z) + (-(z * Q)) * Q.transpose = z
  rw [← mul_assoc P, ppt, neg_mul, mul_assoc z, qqt]
  noncomm_ring

theorem TC (z : Box) : T (C z) = z := by
  change -((z * Q.transpose) * Q) - P.transpose * -(P * z) = z
  rw [mul_assoc z, qtq, mul_neg, ← mul_assoc P.transpose, ptp]
  noncomm_ring

theorem decomposition (x : Box × Box) : C (T x) + S (A x) = x := by
  rcases x with ⟨u,v⟩
  apply Prod.ext
  · change (-(u * Q) - P.transpose * v) * Q.transpose +
      P.transpose * (P * u + v * Q.transpose) = u
    rw [sub_mul, neg_mul, mul_assoc u, qqt, mul_add, ← mul_assoc P.transpose, ptp]
    noncomm_ring
  · change -(P * (-(u * Q) - P.transpose * v)) + -((P * u + v * Q.transpose) * Q) = v
    rw [mul_sub, mul_neg, ← mul_assoc P P.transpose, ppt, add_mul, mul_assoc v, qtq]
    noncomm_ring

theorem integral_surjection : Function.Surjective A := fun z => ⟨S z, AS z⟩
theorem integral_injection : Function.Injective C := (show Function.LeftInverse T C from TC).injective

theorem integral_kernel (x : Box × Box) : A x = 0 ↔ ∃ z, C z = x := by
  constructor
  · intro h
    refine ⟨T x, ?_⟩
    have zeroS : S 0 = 0 := by
      apply Prod.ext <;> simp [S]
    simpa only [h, zeroS, add_zero] using decomposition x
  · rintro ⟨z, rfl⟩
    exact AC z

def delta (k : Cell) : Box := fun a b => if (a,b) = k then 1 else 0

theorem red_columns_agree : ∀ k r : Cell, A (delta k, 0) r.1 r.2 = red k r := by decide
theorem blue_columns_agree : ∀ k r : Cell, A (0, delta k) r.1 r.2 = blue k r := by decide

#print axioms integral_kernel
#print axioms integral_surjection
#print axioms integral_injection
#print axioms red_columns_agree
#print axioms blue_columns_agree
end W01Tensor
