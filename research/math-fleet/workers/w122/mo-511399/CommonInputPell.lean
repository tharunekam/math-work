import Mathlib

namespace W122.CommonInputPell

def moved (u v d e A L P Q b : ℤ) : ℤ :=
  b + d * e * ((u + v + 2 * u * v * b) * L ^ 2 + 2 * A * L * P * Q)

theorem seed_norm (u v d e P Q b : ℤ)
    (hp : d * P ^ 2 = 1 + u * b) (hq : e * Q ^ 2 = 1 + v * b) :
    v * d * P ^ 2 - u * e * Q ^ 2 = v - u := by
  linear_combination v * hp - u * hq

theorem norm_step (u v d e A L P Q : ℤ) :
    v * d * (A * P + u * e * L * Q) ^ 2 - u * e * (v * d * L * P + A * Q) ^ 2 =
      (A ^ 2 - u * v * d * e * L ^ 2) * (v * d * P ^ 2 - u * e * Q ^ 2) := by
  ring

theorem preserved_norm (u v d e A L P Q : ℤ)
    (hu : A ^ 2 - u * v * d * e * L ^ 2 = 1)
    (hn : v * d * P ^ 2 - u * e * Q ^ 2 = v - u) :
    v * d * (A * P + u * e * L * Q) ^ 2 - u * e * (v * d * L * P + A * Q) ^ 2 =
      v - u := by
  rw [norm_step, hu, hn, one_mul]

theorem first_square (u v d e A L P Q b : ℤ)
    (hu : A ^ 2 = 1 + u * v * d * e * L ^ 2)
    (hp : d * P ^ 2 = 1 + u * b) (hq : e * Q ^ 2 = 1 + v * b) :
    d * (A * P + u * e * L * Q) ^ 2 = 1 + u * moved u v d e A L P Q b := by
  calc
    _ = A ^ 2 * (d * P ^ 2) + 2 * d * A * P * u * e * L * Q +
        u ^ 2 * d * e * L ^ 2 * (e * Q ^ 2) := by ring
    _ = _ := by rw [hu, hp, hq]; unfold moved; ring

theorem second_square (u v d e A L P Q b : ℤ)
    (hu : A ^ 2 = 1 + u * v * d * e * L ^ 2)
    (hp : d * P ^ 2 = 1 + u * b) (hq : e * Q ^ 2 = 1 + v * b) :
    e * (v * d * L * P + A * Q) ^ 2 = 1 + v * moved u v d e A L P Q b := by
  calc
    _ = A ^ 2 * (e * Q ^ 2) + 2 * e * A * Q * v * d * L * P +
        v ^ 2 * e * d * L ^ 2 * (d * P ^ 2) := by ring
    _ = _ := by rw [hu, hp, hq]; unfold moved; ring

theorem descent_gap (u v d e A L P Q : ℤ)
    (hu : A ^ 2 - u * v * d * e * L ^ 2 = 1)
    (hn : v * d * P ^ 2 - u * e * Q ^ 2 = v - u) :
    v * d * ((u * e * L * Q) ^ 2 - ((A - 1) * P) ^ 2) =
      (A - 1) * (2 * v * d * P ^ 2 - (A + 1) * (v - u)) := by
  linear_combination -(u * e * Q ^ 2) * hu - (A ^ 2 - 1) * hn

theorem inverse_first (u v d e A L P Q : ℤ)
    (hu : A ^ 2 - u * v * d * e * L ^ 2 = 1) :
    A * (A * P + u * e * L * Q) - u * e * L * (v * d * L * P + A * Q) = P := by
  linear_combination P * hu

theorem inverse_second (u v d e A L P Q : ℤ)
    (hu : A ^ 2 - u * v * d * e * L ^ 2 = 1) :
    A * (v * d * L * P + A * Q) - v * d * L * (A * P + u * e * L * Q) = Q := by
  linear_combination Q * hu

theorem split_factor (t s P Q : ℤ) :
    (t * P - s * Q) * (t * P + s * Q) = t ^ 2 * P ^ 2 - s ^ 2 * Q ^ 2 := by
  ring

theorem triple_square (u a b c d e f P Q R T : ℤ)
    (ha : 1 + u * a = d * P ^ 2) (hb : 1 + u * b = e * Q ^ 2)
    (hc : 1 + u * c = f * R ^ 2) (ht : d * e * f = T ^ 2) :
    (1 + u * a) * (1 + u * b) * (1 + u * c) = (T * P * Q * R) ^ 2 := by
  rw [ha, hb, hc]
  calc
    _ = (d * e * f) * (P * Q * R) ^ 2 := by ring
    _ = _ := by rw [ht]; ring

end W122.CommonInputPell
