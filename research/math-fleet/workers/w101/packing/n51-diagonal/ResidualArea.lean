/-! Positive square areas cannot split either residual board area in the N=51
126-by-176 construction. Include the registered reduction's imports first. -/
namespace OblongCertificate

set_option maxRecDepth 400000 in
set_option maxHeartbeats 12000000 in
private theorem finite_two_squares :
    ∀ a b : Fin 177, 0 < a.val → 0 < b.val →
      a.val * a.val + b.val * b.val ≠ 126 * 126 ∧
      a.val * a.val + b.val * b.val ≠ 176 * 176 := by decide

theorem residual_area_not_two_squares (a b s : ℕ) (ha : 0 < a) (hb : 0 < b)
    (hs : s = 126 ∨ s = 176) : a * a + b * b ≠ s * s := by
  intro e
  have bound (z : ℕ) (le : z * z ≤ 176 * 176) : z < 177 := by
    by_contra! large
    have sq := Nat.mul_le_mul large large
    omega
  have area : a * a + b * b ≤ 176 * 176 := by
    rcases hs with h | h <;> rw [h] at e <;> omega
  have aa : a < 177 := bound a (by omega)
  have bb : b < 177 := bound b (by omega)
  have both := finite_two_squares ⟨a, aa⟩ ⟨b, bb⟩ ha hb
  rcases hs with rfl | rfl
  · exact both.1 e
  · exact both.2 e

#print axioms residual_area_not_two_squares
end OblongCertificate
