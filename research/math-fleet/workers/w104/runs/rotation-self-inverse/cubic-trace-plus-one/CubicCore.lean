import Mathlib

/-! W104/W23 continuation, cubic trace plus one obstruction.
The abstract algebra here is a candidate, not a verified canonical A401119 proof.
No involution hypothesis on the multiplicative map is needed. -/
namespace MathFleet.W104.CubicTrace

theorem trace_cube {F : Type*} [Field F] (t u : F)
    (h2 : (1 : F) + 1 = 0) (htu : t*u=1) :
    (t+u)*(1+t+u)^2=t^3+u^3 := by
  linear_combination (t+u)*htu + (t^2*u+t*u^2+t^2+u^2+2*t*u+t+u)*h2

private theorem fixed_ne {F : Type*} [Field F] (f : F →* F)
    {w x y : F} (hw : f w=w) (hx : f x=y) (hne : x≠y) : w≠x := by
  intro h
  subst w
  exact hne (hw.symm.trans hx)

private theorem cross_ne {F : Type*} [Field F] {x y z w : F}
    (hs : x+y=z+w) (hp : x*y≠z*w) : x≠z := by
  intro h
  have h' : y=w := add_left_cancel (by simpa only [h] using hs)
  exact hp (by rw [h,h'])

private theorem square_one {F : Type*} [Field F] {x : F}
    (h2 : (1 : F)+1=0) (hx : x^2=1) : x=1 := by
  have h : (x-1)*(x-1)=0 := by
    linear_combination hx+(1-x)*h2
  rcases mul_eq_zero.mp h with h | h
  · exact sub_eq_zero.mp h
  · exact sub_eq_zero.mp h

/-- Three disjoint raw pairs, with common nonzero direction and common
power-map difference. Normalizing by the direction is a separate transfer. -/
theorem cubic_six {F : Type*} [Field F] (f : F →* F) (t u a k : F)
    (h2 : (1 : F)+1=0) (htu : t*u=1) (htne : t≠u)
    (ha : a=1+t+u) (hk : k*a^2=1)
    (ht : f t=u) (hu : f u=t) (hf : f a=a) (hfk : f k=k) :
    ([1,a,t,u,k*t^3,k*u^3] : List F).Nodup ∧
    (t+u≠0) ∧ (1+a=t+u) ∧ (k*t^3+k*u^3=t+u) ∧
    (f 1+f a=t+u) ∧ (f t+f u=t+u) ∧
    (f (k*t^3)+f (k*u^3)=t+u) := by
  let c := k*t^3
  let v := k*u^3
  have hr : t+u≠0 := by
    intro h
    apply htne
    linear_combination h-u*h2
  have hsum : 1+a=t+u := by linear_combination ha+h2
  have h1a : (1:F)≠a := by
    intro h
    apply hr
    rw [← hsum, ← h, h2]
  have hcv : c+v=t+u := by
    change k*t^3+k*u^3=t+u
    rw [← mul_add, ← trace_cube t u h2 htu, ← ha]
    calc
      k*((t+u)*a^2)=(t+u)*(k*a^2) := by ring
      _=t+u := by rw [hk,mul_one]
  have hcvne : c≠v := by
    intro h
    apply hr
    rw [← hcv,h]
    linear_combination v*h2
  have hcu : f c=v := by simp [c,v,hfk,ht]
  have hvc : f v=c := by simp [c,v,hfk,hu]
  have hprod_cv : c*v=k^2 := by
    change (k*t^3)*(k*u^3)=k^2
    calc
      (k*t^3)*(k*u^3)=k^2*(t*u)^3 := by ring
      _=k^2 := by rw [htu,one_pow,mul_one]
  have hk2 : k^2≠1 := by
    intro h
    have hk1 : k=1 := square_one h2 h
    have ha2 : a^2=1 := by simpa [hk1] using hk
    exact h1a (square_one h2 ha2).symm
  have hp : t*u≠c*v := by rw [htu,hprod_cv]; exact Ne.symm hk2
  have htc : t≠c := cross_ne hcv.symm hp
  have htv : t≠v := cross_ne (by rw [add_comm v c]; exact hcv.symm)
    (by rw [mul_comm v c]; exact hp)
  have huc : u≠c := cross_ne (by rw [add_comm u t]; exact hcv.symm)
    (by rw [mul_comm u t]; exact hp)
  have huv : u≠v := cross_ne (by rw [add_comm u t,add_comm v c]; exact hcv.symm)
    (by rw [mul_comm u t,mul_comm v c]; exact hp)
  have h1t : (1:F)≠t := fixed_ne f (map_one f) ht htne
  have h1u : (1:F)≠u := fixed_ne f (map_one f) hu htne.symm
  have h1c : (1:F)≠c := fixed_ne f (map_one f) hcu hcvne
  have h1v : (1:F)≠v := fixed_ne f (map_one f) hvc hcvne.symm
  have hat : a≠t := fixed_ne f hf ht htne
  have hau : a≠u := fixed_ne f hf hu htne.symm
  have hac : a≠c := fixed_ne f hf hcu hcvne
  have hav : a≠v := fixed_ne f hf hvc hcvne.symm
  refine ⟨?_,hr,hsum,hcv,?_,?_,?_⟩
  · change ([1,a,t,u,c,v] : List F).Nodup
    simp [h1a,h1t,h1u,h1c,h1v,hat,hau,hac,hav,htne,htc,htv,huc,huv,hcvne]
  · simpa only [map_one,hf] using hsum
  · rw [ht,hu,add_comm u t]
  · change f c+f v=t+u
    rw [hcu,hvc,add_comm v c]
    exact hcv

end MathFleet.W104.CubicTrace
#print axioms MathFleet.W104.CubicTrace.trace_cube
#print axioms MathFleet.W104.CubicTrace.cubic_six
