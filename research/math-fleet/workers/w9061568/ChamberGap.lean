prelude
import Init.Omega

namespace FourPointLines.Chambers

/-- An arbitrary chamber decomposition of the arrangement, expressed through
its counts. The fourth hypothesis bounds triangular faces with two or three
double corners. -/
theorem triangles_without_double
    {f t₂ t₃ t₄ defect tri₀ tri₁ tri₂ tri₃ : Nat}
    (euler : f = 1 + t₂ + 2*t₃ + 3*t₄)
    (melchior : t₂ = t₄ + 3 + defect)
    (faces : tri₀ + tri₁ + tri₂ + tri₃ ≤ f)
    (adjacency : tri₂ + tri₃ ≤ 4*defect)
    (corners : 4*t₂ ≤ tri₁ + 2*tri₂ + 3*tri₃ + 4*defect) :
    tri₀ ≤ 2*t₃ + 9*defect := by omega

/-- If regular chambers all lie close to irregular ones, the double and
triple vertex counts force a strict improvement in the quadratic coefficient.
Here q is the doubled number of pairs of arrangement lines. -/
theorem coefficient_gap
    {q t₂ t₃ t₄ defect f c : Nat}
    (pairs : q = 2*t₂ + 6*t₃ + 12*t₄)
    (melchior : t₂ = t₄ + 3 + defect)
    (floorFaces : 3*t₄ ≤ f) (cover : f ≤ c * (defect+t₃)) :
    (14*c + 6)*t₄ + 6*c ≤ c*q := by
  have h := Nat.le_trans floorFaces cover
  rw [Nat.mul_add] at h
  have he : q = 14*t₄ + 6 + 2*defect + 6*t₃ := by omega
  rw [he]
  simp only [Nat.add_mul, Nat.mul_add, ← Nat.mul_assoc]
  have hd : c * 2 * defect = 2 * (c * defect) := by
    rw [Nat.mul_comm c 2, Nat.mul_assoc]
  have ht : c * 6 * t₃ = 6 * (c * t₃) := by
    rw [Nat.mul_comm c 6, Nat.mul_assoc]
  have hc : c * 14 * t₄ = 14 * c * t₄ := by rw [Nat.mul_comm c 14]
  rw [hd, ht, hc, Nat.mul_comm c 6]
  omega

#print axioms triangles_without_double
#print axioms coefficient_gap
end FourPointLines.Chambers
