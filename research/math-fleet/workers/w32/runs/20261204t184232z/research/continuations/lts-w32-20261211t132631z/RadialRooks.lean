import Mathlib

namespace Fleet661

/-- Equal real parts and norms determine a Gaussian pair up to conjugation. -/
theorem radial_rooks_real_norm_decode (x y u v : ℤ)
    (hre : x = u) (hn : x*x+y*y = u*u+v*v) : y = v ∨ y = -v := by
  subst u
  have h : (y-v)*(y+v)=0 := by nlinarith
  rcases mul_eq_zero.mp h with h | h
  · left; linarith
  · right; linarith

/-- Exact norm expansion for the antipodal mixed vector. -/
theorem radial_rooks_plus_norm (a b c d : ℤ) :
    (a+c)^2+(b+d)^2 = (a^2+b^2)+(c^2+d^2)+2*(a*c+b*d) := by ring

/-- Squared norm of the relative product. -/
theorem radial_rooks_relative_norm (a b c d : ℤ) :
    (a*c+b*d)^2+(b*c-a*d)^2 = (a^2+b^2)*(c^2+d^2) := by ring

/-- Fixed radial levels and equal antipodal distance decode the relative product. -/
theorem radial_rooks_fixed_radial_decode (a b c d e f g h : ℤ)
    (hA : a^2+b^2=e^2+f^2) (hB : c^2+d^2=g^2+h^2)
    (hD : (a+c)^2+(b+d)^2=(e+g)^2+(f+h)^2) :
    a*c+b*d=e*g+f*h ∧
      (b*c-a*d=f*g-e*h ∨ b*c-a*d= -(f*g-e*h)) := by
  have hR : a*c+b*d=e*g+f*h := by nlinarith
  have hN : (a*c+b*d)*(a*c+b*d)+(b*c-a*d)*(b*c-a*d) =
      (e*g+f*h)*(e*g+f*h)+(f*g-e*h)*(f*g-e*h) := by
    calc
      _ = (a^2+b^2)*(c^2+d^2) := by
        simpa only [pow_two] using radial_rooks_relative_norm a b c d
      _ = (e^2+f^2)*(g^2+h^2) := by rw [hA, hB]
      _ = _ := by simpa only [pow_two] using (radial_rooks_relative_norm e f g h).symm
  exact ⟨hR, radial_rooks_real_norm_decode _ _ _ _ hR hN⟩

end Fleet661
