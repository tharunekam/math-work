import Mathlib

namespace W9061577.Oblique

def norm (N b d : ℤ) := b^3-b*d^2-N*d^3

private theorem cancel_coprime (s m x : ℤ) (h : IsCoprime s m)
    (hdiv : m ∣ s*x) : m ∣ x := by
  obtain ⟨u,v,hu⟩ := h
  obtain ⟨k,hk⟩ := hdiv
  refine ⟨u*k+v*x, ?_⟩
  linear_combination -x*hu+u*hk

theorem norm_factor (N j z r a b d : ℤ)
    (curve : 6*j*r^2+(z^3-z)+2*j*(j^2-1)=N)
    (slope : d*z=a*j+b) : j ∣ norm N b d := by
  refine ⟨-d^3*(6*r^2+2*j^2-2)-3*a*d^2*z^2+3*a^2*j*d*z-a^3*j^2+a*d^2, ?_⟩
  have hb : b=d*z-a*j := by linarith only [slope]
  rw [hb]
  unfold norm
  linear_combination d^3*curve

theorem coprime_factors (N j e b d : ℤ) (h : IsCoprime b d)
    (hN : norm N b d=j*e) : IsCoprime j d ∧ IsCoprime e d := by
  obtain ⟨u,v,hbez⟩ := h
  let k := u^3*(b*d+N*d^2)+3*u^2*b^2*v+3*u*b*v^2*d+v^3*d^2
  have hbez3 : (u*b+v*d)^3=1 := by rw [hbez]; norm_num
  unfold norm at hN
  constructor
  · refine ⟨u^3*e,k,?_⟩
    dsimp [k]
    linear_combination hbez3-u^3*hN
  · refine ⟨u^3*j,k,?_⟩
    dsimp [k]
    linear_combination hbez3-u^3*hN

theorem slope_residue (N j e a b d z : ℤ) (hbd : IsCoprime b d)
    (hN : norm N b d=j*e) (hz : d*z=a*j+b) : d ∣ a*b^2+e := by
  apply cancel_coprime b d _ hbd
  refine ⟨a*b*d+a*N*d^2+e*z,?_⟩
  unfold norm at hN
  linear_combination a*hN-e*hz

theorem cubic_residue (N j e b d : ℤ) (hbd : IsCoprime b d)
    (hN : norm N b d=j*e) : ∃ t : ℤ, e ∣ b-t*d ∧ e ∣ t^3-t-N := by
  have cop := ((coprime_factors N j e b d hbd hN).2).symm
  obtain ⟨u,v,hbez⟩ := cop
  let t := u*b
  have hb : b=t*d+e*(v*b) := by
    dsimp [t]
    linear_combination -b*hbez
  refine ⟨t,⟨v*b, by linarith only [hb]⟩,?_⟩
  have scaled : e ∣ d*(d*(d*(t^3-t-N))) := by
    refine ⟨j-3*(t*d)^2*(v*b)-3*t*d*e*(v*b)^2-e^2*(v*b)^3+d^2*(v*b),?_⟩
    unfold norm at hN
    rw [hb] at hN
    linear_combination hN
  have hc : IsCoprime d e := ⟨u,v,hbez⟩
  exact cancel_coprime d e _ hc (cancel_coprime d e _ hc (cancel_coprime d e _ hc scaled))

theorem square_filter (N j z r a b d e : ℤ) (hj : j≠0)
    (curve : 6*j*r^2+(z^3-z)+2*j*(j^2-1)=N)
    (hz : d*z=a*j+b) (hN : norm N b d=j*e) :
    6*d^3*r^2 = -e+2*d^3+a*d^2-3*a*b^2-3*a^2*b*j-(a^3+2*d^3)*j^2 := by
  apply mul_left_cancel₀ hj
  have hb : b=d*z-a*j := by linarith only [hz]
  unfold norm at hN
  rw [hb] at hN ⊢
  linear_combination d^3*curve-hN

end W9061577.Oblique
