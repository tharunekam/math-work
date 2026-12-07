import Mathlib

namespace Fleet661

/-- Algebraic core of the squared-denominator row obstruction. -/
theorem shell_row_collision_factor (a b t u c Q : ℤ)
    (h : c * (a*t-b*u) = -Q*(t^2-u^2)) :
    (t^2-u^2)*(c^2*a^2+c*Q*(a*t+b*u)) =
      c^2*(b^2-a^2)*u^2 := by
  linear_combination c*(a*t+b*u)*h

/-- Cancellation through an explicit Bezout certificate. -/
theorem shell_row_square_divisible (a b t u c Q v w : ℤ)
    (h : c*(a*t-b*u) = -Q*(t^2-u^2))
    (hdiv : Q^2 ∣ b^2-a^2)
    (hbez : (c^2*a^2+c*Q*(a*t+b*u))*v + Q^2*w = 1) :
    Q^2 ∣ t^2-u^2 := by
  obtain ⟨k,hk⟩ := hdiv
  have hf := shell_row_collision_factor a b t u c Q h
  refine ⟨c^2*k*u^2*v+(t^2-u^2)*w, ?_⟩
  calc
    t^2-u^2 = (t^2-u^2)*1 := by ring
    _ = (t^2-u^2)*((c^2*a^2+c*Q*(a*t+b*u))*v+Q^2*w) := by rw [hbez]
    _ = ((t^2-u^2)*(c^2*a^2+c*Q*(a*t+b*u)))*v+
        (t^2-u^2)*Q^2*w := by ring
    _ = Q^2*(c^2*k*u^2*v+(t^2-u^2)*w) := by rw [hf,hk]; ring

theorem shell_row_unique_of_square_eq (a b t u : ℤ)
    (ha : 0 < a) (hb : 0 < b) (ht : t ≠ 0)
    (h : a*t=b*u) (hs : t^2=u^2) : a=b ∧ t=u := by
  have hf : (t-u)*(t+u)=0 := by nlinarith
  rcases mul_eq_zero.mp hf with h₁ | h₂
  · have htu : t=u := by omega
    subst u
    have hz : (a-b)*t=0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz
    · exact ⟨by omega, rfl⟩
    · exact (ht hz).elim
  · have htu : u = -t := by omega
    rw [htu] at h
    have hz : (a+b)*t=0 := by nlinarith
    rcases mul_eq_zero.mp hz with hz | hz
    · omega
    · exact (ht hz).elim

theorem shell_row_nonzero_sharp_example :
    (4*4*3^2+1^2 : ℤ) = 3*3*3^2+8^2 ∧
    (3*10^2+2*1*10 : ℤ) = 3*8^2+2*8*8 ∧
    (3^2 : ℤ) ∣ (10^2-8^2) ∧ ¬ ((3^3 : ℤ) ∣ (10^2-8^2)) := by
  norm_num

end Fleet661
