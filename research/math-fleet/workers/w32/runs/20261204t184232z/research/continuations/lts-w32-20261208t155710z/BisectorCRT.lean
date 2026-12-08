import Mathlib

namespace Fleet661

/-- Research-only algebra: primitive line parameter norm identity. -/
theorem bisector_crt_norm_identity (x y a b k : ℤ) :
    (a^2+b^2) * ((x+k*a)^2+(y+k*b)^2) =
      (x*a+y*b+k*(a^2+b^2))^2+(x*b-y*a)^2 := by
  ring

/-- Two equal squared distances force a linear bisector equation. -/
theorem bisector_crt_linear (x y u v s t : ℤ)
    (h : (x-u)^2+(y-v)^2 = (x-s)^2+(y-t)^2) :
    2*(x*(u-s)+y*(v-t)) = u^2+v^2-s^2-t^2 := by
  nlinarith

/-- If the norm of the direction is nonzero, a zero determinant and norm force zero. -/
theorem bisector_crt_forced_zero {F : Type*} [Field F]
    (x y a b : F) (hm : a^2+b^2 ≠ 0)
    (hn : x^2+y^2 = 0) (hd : x*b-y*a = 0) : x = 0 ∧ y = 0 := by
  have hs : (x*a+y*b)^2 = 0 := by
    calc
      (x*a+y*b)^2 = (a^2+b^2)*(x^2+y^2)-(x*b-y*a)^2 := by ring
      _ = 0 := by rw [hn, hd]; ring
  have hz : x*a+y*b = 0 := by
    exact pow_eq_zero hs
  have hx : x*(a^2+b^2) = 0 := by
    calc
      x*(a^2+b^2) = a*(x*a+y*b)+b*(x*b-y*a) := by ring
      _ = 0 := by rw [hz,hd]; ring
  have hy : y*(a^2+b^2) = 0 := by
    calc
      y*(a^2+b^2) = b*(x*a+y*b)-a*(x*b-y*a) := by ring
      _ = 0 := by rw [hz,hd]; ring
  exact ⟨(mul_eq_zero.mp hx).resolve_right hm, (mul_eq_zero.mp hy).resolve_right hm⟩

end Fleet661
