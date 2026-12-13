import Mathlib

namespace Fleet661LabelSensitive

/-- Elementary equal-product difference identity used in the Gaussian valuation step. -/
theorem equal_product_difference {R : Type*} [CommRing R]
    (a b c d : R) (h : a*b=c*d) : a*(b-d)=(c-a)*d := by
  linear_combination h

theorem square_sub_even (x : ℤ) : (2 : ℤ) ∣ x^2-x := by
  obtain ⟨k,hk⟩ : ∃ k : ℤ, x=2*k ∨ x=2*k+1 := ⟨x/2, by omega⟩
  rcases hk with hk | hk
  · refine ⟨2*k^2-k, ?_⟩
    rw [hk]
    ring
  · refine ⟨2*k^2+k, ?_⟩
    rw [hk]
    ring

/-- For an odd rational denominator, the actual circle secant equation implies
both the trace congruence and the parity congruence, without assuming either. -/
theorem normalized_secant (q a b X Y x y k : ℤ)
    (hq : q=2*k+1)
    (h : q*(x^2+y^2+2*(X*x+Y*y))=2*(a*x+b*y)) :
    (q ∣ a*x+b*y) ∧ (2 ∣ x+y) := by
  let N := x^2+y^2+2*(X*x+Y*y)
  let w := a*x+b*y-k*N
  have hN : N=2*w := by
    dsimp [w,N]
    linear_combination h-(x^2+y^2+2*(X*x+Y*y))*hq
  constructor
  · refine ⟨w, ?_⟩
    have hh : 2*(a*x+b*y)=2*(q*w) := by
      calc
        2*(a*x+b*y) = q*N := h.symm
        _ = 2*(q*w) := by rw [hN]; ring
    omega
  · obtain ⟨e,he⟩ := square_sub_even x
    obtain ⟨f,hf⟩ := square_sub_even y
    refine ⟨w-e-f-X*x-Y*y, ?_⟩
    dsimp [N] at hN
    linear_combination hN-he-hf

/-- Two trace congruences give determinant divisibility using an explicit
Bezout certificate for the primitive center numerator and denominator. -/
theorem trace_det_dvd (q a b x y u v α β γ r s : ℤ)
    (hb : a*α+b*β+q*γ=1)
    (h1 : a*x+b*y=q*r) (h2 : a*u+b*v=q*s) :
    q ∣ x*v-y*u := by
  refine ⟨α*(r*v-s*y)+β*(x*s-u*r)+γ*(x*v-y*u), ?_⟩
  linear_combination (α*v-β*u)*h1+(β*x-α*y)*h2-(x*v-y*u)*hb

/-- The parity-sharp doubled triangle area for a central rational circle. -/
theorem central_circle_triangle (q a b X Y x y u v k α β γ : ℤ)
    (hq : q=2*k+1) (hb : a*α+b*β+q*γ=1)
    (h1 : q*(x^2+y^2+2*(X*x+Y*y))=2*(a*x+b*y))
    (h2 : q*(u^2+v^2+2*(X*u+Y*v))=2*(a*u+b*v)) :
    2*q ∣ x*v-y*u := by
  obtain ⟨⟨r,hr⟩,⟨c,hc⟩⟩ := normalized_secant q a b X Y x y k hq h1
  obtain ⟨⟨s,hs⟩,⟨d,hd⟩⟩ := normalized_secant q a b X Y u v k hq h2
  obtain ⟨t,ht⟩ := trace_det_dvd q a b x y u v α β γ r s hb hr hs
  have he : x*v-y*u=2*(x*d-c*u) := by
    linear_combination x*hd-u*hc
  have hw : t=2*(x*d-c*u-k*t) := by
    linear_combination he-ht-t*hq
  refine ⟨x*d-c*u-k*t, ?_⟩
  calc
    x*v-y*u = q*t := ht
    _ = q*(2*(x*d-c*u-k*t)) := congrArg (fun z => q*z) hw
    _ = (2*q)*(x*d-c*u-k*t) := by ring

theorem gaussian_det_scale (j l x y u v : ℤ) :
    (j*x-l*y)*(l*u+j*v)-(l*x+j*y)*(j*u-l*v) =
      (j^2+l^2)*(x*v-y*u) := by
  ring

/-- Scaling the actual normalized circle by an integer Gaussian factor J
multiplies its parity-sharp determinant divisor by N(J). -/
theorem scaled_circle_triangle (q a b X Y x y u v k α β γ j l : ℤ)
    (hq : q=2*k+1) (hb : a*α+b*β+q*γ=1)
    (h1 : q*(x^2+y^2+2*(X*x+Y*y))=2*(a*x+b*y))
    (h2 : q*(u^2+v^2+2*(X*u+Y*v))=2*(a*u+b*v)) :
    2*q*(j^2+l^2) ∣ (j*x-l*y)*(l*u+j*v)-(l*x+j*y)*(j*u-l*v) := by
  obtain ⟨t,ht⟩ := central_circle_triangle q a b X Y x y u v k α β γ hq hb h1 h2
  refine ⟨t, ?_⟩
  rw [gaussian_det_scale,ht]
  ring

end Fleet661LabelSensitive
