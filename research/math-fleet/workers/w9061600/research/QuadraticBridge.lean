import Mathlib
import Gauss82

namespace Mordell82

namespace QuadraticBridge

abbrev R := Zsqrtd (82 : ℤ)

def alpha (x : ℤ) : R := ⟨x, 1⟩

def vec (x y u v : ℤ) : R := ⟨y*u + x*v, v⟩

/-- The integral coefficients of (yu+(x+√82)v)³/(x+√82). -/
def quotientCube (x y u v : ℤ) : R :=
  ⟨x*u^3 + 3*y^2*u^2*v + 3*x*y*u*v^2 + (x^2+82)*v^3,
   -u^3 + 3*y*u*v^2 + 2*x*v^3⟩

theorem cube_identity (x y u v : ℤ) (eqn : x^2-y^3=82) :
    vec x y u v ^ 3 = alpha x * quotientCube x y u v := by
  apply Zsqrtd.ext
  · simp [vec, alpha, quotientCube, pow_succ] <;> linear_combination -(u^3)*eqn
  · simp [vec, alpha, quotientCube, pow_succ] <;> ring

theorem vector_norm (x y u v : ℤ) (eqn : x^2-y^3=82) :
    (vec x y u v).norm = y * Gauss.value y x (y^2) u v := by
  dsimp [vec, Zsqrtd.norm, Gauss.value]
  linear_combination v^2 * eqn

theorem alpha_norm (x y : ℤ) (eqn : x^2-y^3=82) : (alpha x).norm = y^3 := by
  dsimp [alpha, Zsqrtd.norm]
  linear_combination eqn

theorem quotient_norm (x y u v : ℤ) (hy : y ≠ 0) (eqn : x^2-y^3=82) :
    (quotientCube x y u v).norm = (Gauss.value y x (y^2) u v)^3 := by
  have hn := congrArg Zsqrtd.norm (cube_identity x y u v eqn)
  change (vec x y u v ^ 3).norm = (alpha x * quotientCube x y u v).norm at hn
  have cubeNorm (w : R) : (w^3).norm = w.norm^3 := by
    simpa only [pow_succ, pow_zero, one_mul, Zsqrtd.norm_mul]
  rw [cubeNorm, Zsqrtd.norm_mul, vector_norm x y u v eqn, alpha_norm x y eqn, mul_pow] at hn
  exact mul_left_cancel₀ (pow_ne_zero 3 hy) hn.symm

theorem scalar_cancel (n : ℤ) (hn : n ≠ 0) {w z : R} (he : (n : R)*w = (n : R)*z) :
    w = z := by
  apply Zsqrtd.ext
  · have hr := congrArg Zsqrtd.re he
    simpa using (mul_left_cancel₀ hn (show n*w.re = n*z.re by simpa using hr))
  · have hi := congrArg Zsqrtd.im he
    simpa using (mul_left_cancel₀ hn (show n*w.im = n*z.im by simpa using hi))

theorem norm_cancel (a : R) (ha : a.norm ≠ 0) {w z : R} (he : a*w = a*z) : w = z := by
  apply scalar_cancel a.norm ha
  rw [Zsqrtd.norm_eq_mul_conj]
  calc
    a * star a * w = star a * (a*w) := by ring
    _ = star a * (a*z) := by rw [he]
    _ = a * star a * z := by ring

theorem mixed_product (x y u v s t : ℤ) (eqn : x^2-y^3=82) (det : u*t-v*s=1) :
    star (vec x y u v) * vec x y s t = (y : R) *
      (⟨Gauss.mixed y x (y^2) u v s t, 1⟩ : R) := by
  apply Zsqrtd.ext
  · simp [vec, Gauss.mixed] <;> linear_combination v*t*eqn
  · simp [vec] <;> linear_combination y*det

theorem change_vector (x y u v s t : ℤ) (hy : y ≠ 0) (eqn : x^2-y^3=82)
    (det : u*t-v*s=1) :
    vec x y u v * (⟨Gauss.mixed y x (y^2) u v s t, 1⟩ : R) =
      (Gauss.value y x (y^2) u v : R) * vec x y s t := by
  let w := vec x y u v
  let z := vec x y s t
  let B : R := ⟨Gauss.mixed y x (y^2) u v s t, 1⟩
  let A := Gauss.value y x (y^2) u v
  have hm : star w * z = (y : R)*B := mixed_product x y u v s t eqn det
  have hn : w.norm = y*A := vector_norm x y u v eqn
  have hnorm : w * star w = (y : R)*(A : R) := by
    rw [← Zsqrtd.norm_eq_mul_conj, hn, Int.cast_mul]
  apply scalar_cancel y hy
  change (y : R)*(w*B) = (y : R)*((A : R)*z)
  calc
    (y : R)*(w*B) = w*((y : R)*B) := by ring
    _ = w*(star w*z) := by rw [hm]
    _ = (w*star w)*z := by ring
    _ = (y : R)*((A : R)*z) := by rw [hnorm]; ring

theorem cubic_divisibility (x y u v s t : ℤ) (hy : y ≠ 0) (eqn : x^2-y^3=82)
    (det : u*t-v*s=1) :
    quotientCube x y u v * (⟨Gauss.mixed y x (y^2) u v s t, 1⟩ : R)^3 =
      ((Gauss.value y x (y^2) u v ^ 3 : ℤ) : R) * quotientCube x y s t := by
  let w := vec x y u v
  let z := vec x y s t
  let E := quotientCube x y u v
  let T := quotientCube x y s t
  let B : R := ⟨Gauss.mixed y x (y^2) u v s t, 1⟩
  let A := Gauss.value y x (y^2) u v
  have hw : w^3 = alpha x * E := cube_identity x y u v eqn
  have hz : z^3 = alpha x * T := cube_identity x y s t eqn
  have hc : w*B = (A : R)*z := change_vector x y u v s t hy eqn det
  apply norm_cancel (alpha x) (by rw [alpha_norm x y eqn]; exact pow_ne_zero 3 hy)
  change alpha x * (E*B^3) = alpha x * (((A^3 : ℤ) : R)*T)
  calc
    alpha x * (E*B^3) = (alpha x*E)*B^3 := by ring
    _ = (w*B)^3 := by rw [← hw, mul_pow]
    _ = ((A : R)*z)^3 := by rw [hc]
    _ = alpha x * (((A^3 : ℤ) : R)*T) := by rw [mul_pow, hz, Int.cast_pow]; ring

end QuadraticBridge
end Mordell82

#print axioms Mordell82.QuadraticBridge.cubic_divisibility
#print axioms Mordell82.QuadraticBridge.quotient_norm
