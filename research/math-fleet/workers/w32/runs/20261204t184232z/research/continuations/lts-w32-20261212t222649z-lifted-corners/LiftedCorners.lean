import Mathlib

namespace Fleet661

-- Elementary interfaces only; the full p-adic classification remains an ordinary proof.
theorem liftedCorner_scaledTransfer {R : Type*} [CommRing R] [IsDomain R]
    (P Q H u d v z : R) (hP : P ≠ 0)
    (he : (P * u) * v = (P * u + P * H * d) * (Q * H * z)) :
    u * (v - Q * H * z) = Q * H ^ 2 * d * z := by
  apply mul_left_cancel₀ hP
  calc
    P * (u * (v - Q * H * z)) =
        (P * u) * v - (P * u) * (Q * H * z) := by ring
    _ = (P * u + P * H * d) * (Q * H * z) -
        (P * u) * (Q * H * z) := by rw [he]
    _ = P * (Q * H ^ 2 * d * z) := by ring

theorem liftedCorner_bezoutDvd {R : Type*} [CommRing R]
    (u H d c w t : R) (he : u * d = H * c)
    (hu : u * w + H * t = 1) : H ∣ d := by
  refine ⟨w * c + t * d, ?_⟩
  calc
    d = (u * w + H * t) * d := by rw [hu, one_mul]
    _ = w * (u * d) + H * t * d := by ring
    _ = H * (w * c + t * d) := by rw [he]; ring

theorem liftedCorner_normDvd {R : Type*} [CommRing R] [IsDomain R]
    (P Q H u d v z w t : R) (hP : P ≠ 0)
    (he : (P * u) * v = (P * u + P * H * d) * (Q * H * z))
    (hu : u * w + (Q * H ^ 2) * t = 1) :
    P * Q * H ^ 3 ∣ (P * H * d) * (v - Q * H * z) := by
  have h1 := liftedCorner_scaledTransfer P Q H u d v z hP he
  have h2 : Q * H ^ 2 ∣ v - Q * H * z :=
    liftedCorner_bezoutDvd u (Q * H ^ 2) (v - Q * H * z) (d * z) w t
      (by rw [h1]; ring) hu
  obtain ⟨a, ha⟩ := h2
  refine ⟨d * a, ?_⟩
  rw [ha]
  ring

theorem liftedCorner_evenSep (x y u v : ℤ)
    (he : x ^ 2 + y ^ 2 = u ^ 2 + v ^ 2) :
    (2 : ℤ) ∣ (x - u) ^ 2 + (y - v) ^ 2 := by
  refine ⟨x ^ 2 + y ^ 2 - x * u - y * v, ?_⟩
  calc
    (x - u) ^ 2 + (y - v) ^ 2 =
        (x ^ 2 + y ^ 2) + (u ^ 2 + v ^ 2) - 2 * (x * u + y * v) := by ring
    _ = 2 * (x ^ 2 + y ^ 2 - x * u - y * v) := by rw [← he]; ring

theorem liftedCorner_sharpPair (E : ℤ) :
    (1 : ℤ) ^ 2 + (E - 1) ^ 2 = (1 - E) ^ 2 + (-1 : ℤ) ^ 2 ∧
    (1 - (1 - E)) ^ 2 + ((E - 1) - (-1)) ^ 2 = 2 * E ^ 2 := by
  constructor <;> ring

theorem liftedCorner_doubleSignDifference (X a b : ℤ) :
    (X + a + b) ^ 2 + (X - a - b) ^ 2 -
      (X + a - b) ^ 2 - (X - a + b) ^ 2 = 8 * a * b := by
  ring

end Fleet661
