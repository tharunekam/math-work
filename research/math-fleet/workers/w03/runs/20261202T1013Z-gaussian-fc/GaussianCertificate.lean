import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Coprime.Lemmas

namespace GaussianCertificate

/-- A Bézout identity for the integer norms yields one for the Gaussian bases. -/
theorem isCoprime_of_norm_gcd {x y : GaussianInt}
    (h : Int.gcd x.norm y.norm = 1) : IsCoprime x y := by
  have hn : IsCoprime (x.norm : GaussianInt) (y.norm : GaussianInt) :=
    (Int.isCoprime_iff_gcd_eq_one.mpr h).map (Int.castRingHom GaussianInt)
  rw [Zsqrtd.norm_eq_mul_conj, Zsqrtd.norm_eq_mul_conj] at hn
  exact hn.of_mul_left_left.of_mul_right_left

/-- Useful even when the rational norms have a common prime factor. -/
theorem isCoprime_of_bezout {x y a b : GaussianInt}
    (h : a * x + b * y = 1) : IsCoprime x y :=
  ⟨a, b, h⟩

/-- A nonzero, nonunit Gaussian Fermat–Catalan triple. -/
structure PrimitiveIdentity (x y z : GaussianInt) (p q r : ℕ) : Prop where
  p_ge_two : 2 ≤ p
  q_ge_two : 2 ≤ q
  r_ge_two : 2 ≤ r
  hyperbolic : p*q + p*r + q*r < p*q*r
  x_norm_gt_one : 1 < x.norm
  y_norm_gt_one : 1 < y.norm
  z_norm_gt_one : 1 < z.norm
  xy_coprime : IsCoprime x y
  xz_coprime : IsCoprime x z
  yz_coprime : IsCoprime y z
  identity : x^p + y^q = z^r

/-- Ed Pegg Jr.'s published March 2004 control (8+5i)² + (5+3i)³ = (1+2i)⁷. -/
theorem pegg_published_control :
    PrimitiveIdentity ⟨8, 5⟩ ⟨5, 3⟩ ⟨1, 2⟩ 2 3 7 := by
  constructor <;> first | exact isCoprime_of_norm_gcd (by decide) | decide

#print axioms isCoprime_of_norm_gcd
#print axioms isCoprime_of_bezout
#print axioms pegg_published_control

end GaussianCertificate
