import AdaptiveDivisors
import QuadraticNorm

namespace Sierpinski.AdaptiveNorm

/-- Each divisor of the registered quadratic cofactor yields an aligned and
primitive product in ℤ[√−5] of the specific element (10k+1)−10k√−5. -/
theorem registered_primitive_factors (k : ℕ) (h : Sierpinski.AdaptiveDivisors.Adaptive (60*k+1))
    {r : ℕ} (div : r∣600*k^2+20*k+1) :
    ∃ a b c e : ℤ, a^2+5*b^2=(r:ℤ) ∧ (r:ℤ)∣a-(60*(k:ℤ)+1)*b ∧
      a*c-5*b*e=10*(k:ℤ)+1 ∧ a*e+b*c= -(10*(k:ℤ)) ∧
      (r:ℤ)*(c^2+5*e^2)=600*(k:ℤ)^2+20*(k:ℤ)+1 ∧
      a*(c+e)+b*(c-5*e)=1 ∧ c*(a+b)+e*(a-5*b)=1 := by
  have pos : 0<r := Nat.pos_of_dvd_of_pos div (by positivity)
  have cl := Sierpinski.AdaptiveDivisors.quadratic_divisor_twenty k h r div
  have cl4 : r%4=1 := by omega
  have zcl : (r:ℤ)%4=1 := by exact_mod_cast cl4
  obtain ⟨s,hs⟩ := div
  have divides : (r:ℤ)∣600*(k:ℤ)^2+20*(k:ℤ)+1 := ⟨(s:ℤ),by exact_mod_cast hs⟩
  have root : (r:ℤ)∣(60*(k:ℤ)+1)^2+5 := by
    rw [show (60*(k:ℤ)+1)^2+5=6*(600*(k:ℤ)^2+20*(k:ℤ)+1) by ring]
    exact dvd_mul_of_dvd_right divides 6
  have al : (r:ℤ)∣(10*(k:ℤ)+1)-(60*(k:ℤ)+1)*(-(10*(k:ℤ))) := by
    convert divides using 1 <;> ring
  obtain ⟨a,b,c,e,nab,ab,x,y,nce,g,hg⟩ := primitive_quadratic_factors
    (show 0<(r:ℤ) by exact_mod_cast pos) zcl root al (by ring)
  refine ⟨a,b,c,e,nab,ab,x,y,?_,g,hg⟩
  calc
    (r:ℤ)*(c^2+5*e^2)=(10*(k:ℤ)+1)^2+5*(-(10*(k:ℤ)))^2 := nce
    _=600*(k:ℤ)^2+20*(k:ℤ)+1 := by ring

end Sierpinski.AdaptiveNorm
