import ChordSpectrum

namespace Erdos132.ConcentricSpectrumGaps

open Erdos132.ChordSpectrum

private theorem zero_coefficients {P Q R x y z : ℝ}
    (xy : x≠y) (xz : x≠z) (yz : y≠z)
    (rx : P*x^2+Q*x+R=0) (ry : P*y^2+Q*y+R=0) (rz : P*z^2+Q*z+R=0) :
    P=0 ∧ Q=0 ∧ R=0 := by
  have secant {a b : ℝ} (ne : a≠b)
      (ra : P*a^2+Q*a+R=0) (rb : P*b^2+Q*b+R=0) : P*(a+b)+Q=0 := by
    have zero : (a-b)*(P*(a+b)+Q)=0 := by linear_combination ra-rb
    exact (mul_eq_zero.mp zero).resolve_left (sub_ne_zero.mpr ne)
  have first := secant xy rx ry
  have second := secant xz rx rz
  have cancel : P*(y-z)=0 := by linear_combination first-second
  have hp := (mul_eq_zero.mp cancel).resolve_right (sub_ne_zero.mpr yz)
  have hq : Q=0 := by simpa [hp] using first
  exact ⟨hp,hq,by simpa [hp,hq] using rx⟩

/-- Equal squared-radius sums still have bounded gap multiplicity when
the products differ. Both half-gaps belong to the open first quadrant. -/
theorem zero_offset_impossible (x y : Fin 3 → ℝ) (h k b : ℝ)
    (positive : 0<b) (different : b≠1)
    (hs : 0<Real.sin h) (hc : 0<Real.cos h) (ks : 0<Real.sin k) (kc : 0<Real.cos k)
    (inj : Function.Injective (fun i => Real.cos (x i)))
    (left : ∀ i, Real.cos (y i-k)=b*Real.cos (x i-h))
    (right : ∀ i, Real.cos (y i+k)=b*Real.cos (x i+h)) : False := by
  let u (i : Fin 3) := (Real.cos (x i-h)+Real.cos (x i+h))/2
  let v (i : Fin 3) := (Real.cos (x i-h)-Real.cos (x i+h))/2
  let p := Real.sin h ^ 2
  let q := Real.cos h ^ 2
  let r := Real.sin k ^ 2
  let s := Real.cos k ^ 2
  let P := q*r*b^2-s*b^2*p
  let R := s*b^2*p*q-q*r*s
  have root (i : Fin 3) : P*(u i)^2+0*(u i)+R=0 := by
    have xell : p*(u i)^2+q*(v i)^2=p*q := cosine_pair_ellipse (x i) h
    have yell := cosine_pair_ellipse (y i) k
    rw [left i,right i] at yell
    have add : (b*Real.cos (x i-h)+b*Real.cos (x i+h))/2 = b*u i := by dsimp [u]; ring
    have sub : (b*Real.cos (x i-h)-b*Real.cos (x i+h))/2 = b*v i := by dsimp [v]; ring
    rw [add,sub] at yell
    change r*(b*u i)^2+s*(b*v i)^2=r*s at yell
    dsimp only [P,R]
    linear_combination q*yell-s*b^2*xell
  have iu : Function.Injective u := by
    intro i j eq
    apply inj
    have mean (j : Fin 3) : u j = Real.cos (x j)*Real.cos h := by
      dsimp [u]; rw [Real.cos_sub,Real.cos_add]; ring
    rw [mean i,mean j] at eq
    exact mul_right_cancel₀ hc.ne' eq
  obtain ⟨hp,_,hr⟩ := zero_coefficients (iu.ne (by decide : (0:Fin 3)≠1))
    (iu.ne (by decide : (0:Fin 3)≠2)) (iu.ne (by decide : (1:Fin 3)≠2))
    (root 0) (root 1) (root 2)
  have qr : q*r=s*p := by
    have eq : (q*r)*(b^2)=(s*p)*(b^2) := by
      dsimp only [P] at hp
      linear_combination hp
    exact mul_right_cancel₀ (pow_ne_zero _ positive.ne') eq
  have br : b^2*p=r := by
    have zero : (b^2*p-r)*(q*s)=0 := by dsimp only [R] at hr; linear_combination hr
    exact sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
      (mul_ne_zero (pow_ne_zero _ hc.ne') (pow_ne_zero _ kc.ne')))
  have pq : p+q=1 := Real.sin_sq_add_cos_sq h
  have rs : r+s=1 := Real.sin_sq_add_cos_sq k
  have rp : r=p := by
    calc
      r = (p+q)*r := by rw [pq,one_mul]
      _ = p*(r+s) := by linear_combination qr
      _ = p := by rw [rs,mul_one]
  have zero : (b-1)*(b+1)*p=0 := by linear_combination br+rp
  have b1 : b-1=0 := (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right
    (pow_ne_zero _ hs.ne'))).resolve_right (ne_of_gt (by linarith only [positive] : 0<b+1))
  exact different (sub_eq_zero.mp b1)

/-- A nonidentity affine transformation of cosines with positive slope
cannot have the same pair of angular gaps at three different midpoints. -/
theorem no_three (x y : Fin 3 → ℝ) (h k a b : ℝ)
    (positive : 0<b) (different : a≠0 ∨ b≠1)
    (hs : 0<Real.sin h) (hc : 0<Real.cos h) (ks : 0<Real.sin k) (kc : 0<Real.cos k)
    (inj : Function.Injective (fun i => Real.cos (x i)))
    (left : ∀ i, Real.cos (y i-k)=a+b*Real.cos (x i-h))
    (right : ∀ i, Real.cos (y i+k)=a+b*Real.cos (x i+h)) : False := by
  by_cases ha : a=0
  · subst a
    exact zero_offset_impossible x y h k b positive
      (different.resolve_left (fun h => h rfl)) hs hc ks kc inj
      (fun i => by simpa only [zero_add] using left i)
      (fun i => by simpa only [zero_add] using right i)
  · exact no_three_cosine_gaps x y h k a b ha positive.ne' hc.ne' ks.ne' inj left right

end Erdos132.ConcentricSpectrumGaps
#print axioms Erdos132.ConcentricSpectrumGaps.zero_offset_impossible
#print axioms Erdos132.ConcentricSpectrumGaps.no_three
