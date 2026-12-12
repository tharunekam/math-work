
namespace Fleet661

/-- Exact norm difference for two disjoint blocks with a common phase. -/
theorem sharedPhase_actual_transport_delta (P a b p q : ℤ) :
    ((a*p*q+P*q)^2+(b*p*q-P*p)^2) -
    ((a*p*q+P*p)^2+(-b*p*q-P*q)^2) =
      2*P*p*q*(a*(q-p)-b*(p+q)) := by ring

/-- The matching slope condition gives equality of attained squared norms. -/
theorem sharedPhase_actual_transport (P a b p q : ℤ)
    (h : a*(q-p)=b*(p+q)) :
    (a*p*q+P*q)^2+(b*p*q-P*p)^2 =
    (a*p*q+P*p)^2+(-b*p*q-P*q)^2 := by
  have hd := sharedPhase_actual_transport_delta P a b p q
  rw [h, sub_self, mul_zero] at hd
  exact sub_eq_zero.mp hd

/-- A finite shared rotation has the fourth-power factor from each local unit. -/
theorem sharedPhase_fourth_local_factor (x y u : ℂ) (hu : u^4=1) :
    y^4-x^4=(y-u*x)*(y^3+y^2*(u*x)+y*(u*x)^2+(u*x)^3) := by
  calc
    y^4-x^4 = y^4-(u*x)^4 := by rw [mul_pow, hu, one_mul]
    _ = _ := by ring

/-- The strict CRT direction budget forces the reduced ratio to be a sign. -/
theorem sharedPhase_direction_sign (p r s k : ℤ) (hp : 0<p)
    (hsmall : -p < r^2-s^2 ∧ r^2-s^2 < p)
    (h : r^2-s^2=p*k) : r=s ∨ r= -s := by
  have hz := sharedAffine_small_multiple p (r^2-s^2) k hp hsmall h
  have hf : (r-s)*(r+s)=0 := by
    calc
      (r-s)*(r+s)=r^2-s^2 := by ring
      _=0 := hz
  rcases mul_eq_zero.mp hf with hf | hf
  · left
    omega
  · right
    omega

/-- Adding an unchanged block preserves a norm equality exactly under orthogonality. -/
theorem sharedPhase_unchanged_delta (x y u v a b : ℤ) :
    (x+a)^2+(y+b)^2-((u+a)^2+(v+b)^2) =
      x^2+y^2-(u^2+v^2)+2*(a*(x-u)+b*(y-v)) := by ring

end Fleet661
