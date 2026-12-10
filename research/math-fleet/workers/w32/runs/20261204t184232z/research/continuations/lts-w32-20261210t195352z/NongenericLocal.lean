import Mathlib

namespace Fleet661

/-- Removing separation does not create more than two scalar pairs at a fixed gap and label. -/
theorem nongenericLocal_fixed_gap (T a b c d : ℤ)
    (hg : a-b=c-d)
    (he : (a+b)^2+T^2*(a-b)^2=(c+d)^2+T^2*(c-d)^2) :
    (a=c ∧ b=d) ∨ (a= -d ∧ b= -c) := by
  rw [hg] at he
  have hs : (a+b)^2=(c+d)^2 := by linarith only [he]
  have h : (a+b-(c+d))*(a+b+(c+d))=0 := by nlinarith only [hs]
  rcases mul_eq_zero.mp h with h | h
  · left; exact ⟨by omega, by omega⟩
  · right; exact ⟨by omega, by omega⟩

/-- Coupling the buffer and scalar sums transports the common actual norm. -/
theorem nongenericLocal_coupled_norm (t T u d C x y : ℤ)
    (hs : x+y=t*u) (hg : x-y=d) (hc : u^2+T^2*d^2=C) :
    (x+y)^2+(T*t)^2*(x-y)^2=t^2*C := by
  rw [hs,hg,← hc]
  ring

/-- A common local label forces a product divisibility at the full gap modulus. -/
theorem nongenericLocal_gap_divisibility (T S a b c d k l : ℤ)
    (h1 : a-b=S*k) (h2 : c-d=S*l)
    (he : (a+b)^2+T^2*(a-b)^2=(c+d)^2+T^2*(c-d)^2) :
    (T*S)^2 ∣ (a+b-(c+d))*(a+b+(c+d)) := by
  refine ⟨l^2-k^2, ?_⟩
  calc
    (a+b-(c+d))*(a+b+(c+d)) = T^2*((c-d)^2-(a-b)^2) := by
      linear_combination he
    _ = (T*S)^2*(l^2-k^2) := by rw [h1,h2]; ring

/-- Coprime side cancellation transports the full prime-power cost. -/
theorem nongenericLocal_coprime_cancel (D a b : ℤ) (hc : IsCoprime D b)
    (hd : D ∣ a*b) : D ∣ a := by
  obtain ⟨r,s,hr⟩ := hc
  obtain ⟨k,hk⟩ := hd
  refine ⟨r*a+s*k, ?_⟩
  calc
    a = a*(r*D+s*b) := by rw [hr,mul_one]
    _ = D*(r*a+s*k) := by linear_combination s*hk

/-- Three coefficients of an extra-pin polynomial identify the signed scalar data. -/
theorem nongenericLocal_extra_coeff_decode (a b e c d f : ℤ) (ha : a ≠ 0)
    (h4 : a^2=c^2) (h3 : a*(e-b)=c*(f-d)) (h1 : a*(e+b)=c*(f+d)) :
    (a=c ∧ b=d ∧ e=f) ∨ (a= -c ∧ b= -d ∧ e= -f) := by
  have h : (a-c)*(a+c)=0 := by nlinarith only [h4]
  rcases mul_eq_zero.mp h with h | h
  · have hc : c=a := by omega
    subst c
    have hb2 : 2*(a*(b-d))=0 := by linear_combination h1-h3
    have hb : a*(b-d)=0 := by omega
    have he2 : 2*(a*(e-f))=0 := by linear_combination h1+h3
    have he : a*(e-f)=0 := by omega
    left
    exact ⟨rfl, sub_eq_zero.mp ((mul_eq_zero.mp hb).resolve_left ha),
      sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ha)⟩
  · have hc : c= -a := by omega
    subst c
    have hb2 : 2*(a*(b+d))=0 := by linear_combination h1-h3
    have hb : a*(b+d)=0 := by omega
    have he2 : 2*(a*(e+f))=0 := by linear_combination h1+h3
    have he : a*(e+f)=0 := by omega
    right
    have hb' := (mul_eq_zero.mp hb).resolve_left ha
    have he' := (mul_eq_zero.mp he).resolve_left ha
    exact ⟨by omega, by omega, by omega⟩

end Fleet661
