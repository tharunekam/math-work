import Init
namespace MO511399.DoublingSearch

theorem remainder_identity (x b : Int) :
    x*(1+(b-1)^2*x)-(x^2+3*x+1)=(1+b*x)*(x*b-2*x-1) := by grind

theorem primitive_fraction {x e r w d : Int} (h : e*w^2-x*r^2=1)
    (hr : d ∣ r) (hw : d ∣ w) : d ∣ 1 := by
  obtain ⟨a,ha⟩ := hr
  obtain ⟨b,hb⟩ := hw
  refine ⟨e*b*w-x*a*r,?_⟩
  grind

theorem square_radical_impossible {x e h r w : Int}
    (hx : 0<x) (hh : 0<h) (hr : 0<r) (hw : 0<w)
    (hs : h^2=x*e) (hn : e*w^2-x*r^2=1) : False := by
  have X := Int.mul_pos hx hr
  have H := Int.mul_pos hh hw
  have id : (h*w-x*r)*(h*w+x*r)=x := by grind
  have a : 0<(h*w-x*r) := by
    apply Int.lt_of_mul_lt_mul_right (a:=h*w+x*r)
    · grind
    · omega
  have big := Int.mul_nonneg (show 0≤r-1 by omega) (Int.le_of_lt hx)
  have fac := Int.mul_nonneg (show 0≤h*w-x*r-1 by omega) (show 0≤h*w+x*r by omega)
  grind

theorem legendre_margin {x e r w : Int} (hx : 0<x) (he : 0<e)
    (hr : 0<r) (hw : 0<w) (hd : 2≤x*e) (hn : e*w^2-x*r^2=1) :
    w ≤ x*r ∧ (2*w-x*r)^2 < x*e*w^2 := by
  have xr := Int.mul_pos hx hr
  have rr := Int.mul_pos hr hr
  have aux := Int.mul_pos (show 0<x*e-1 by omega) (Int.mul_pos hx rr)
  have bound : w ≤ x*r := by
    by_cases h : w≤x*r
    · exact h
    · have eq : e*((x*r)^2-w^2)=x*r^2*(x*e-1)-1 := by grind
      have prod := Int.mul_pos he (Int.mul_pos (show 0<w-x*r by omega) (show 0<w+x*r by omega))
      grind
  have pos := Int.mul_nonneg (Int.le_of_lt hw) (show 0≤x*r-w by omega)
  have id : x*e*w^2-(2*w-x*r)^2=x+4*(w*(x*r-w)) := by grind
  exact ⟨bound,by omega⟩

def norm (x e p q : Int) := e*q^2-x*p^2

theorem step {x e a p q pp qq s P Q nextQ D : Int} (nz : Q≠0)
    (h₁ : norm x e p q = -s*Q)
    (h₂ : e*q*qq-x*p*pp=s*P)
    (h₃ : Q*norm x e pp qq=s*(D-P^2))
    (h₄ : Q*nextQ=D-(a*Q-P)^2) :
    norm x e (a*p+pp) (a*q+qq)=s*nextQ ∧
    e*(a*q+qq)*q-x*(a*p+pp)*p=(-s)*(a*Q-P) ∧
    nextQ*norm x e p q=(-s)*(D-(a*Q-P)^2) := by
  have eq : Q*(norm x e (a*p+pp) (a*q+qq)-s*nextQ)=0 := by
    unfold norm at *
    grind
  obtain z | z := Int.mul_eq_zero.mp eq
  · contradiction
  · unfold norm at *
    grind

#print axioms primitive_fraction
#print axioms square_radical_impossible
#print axioms legendre_margin
#print axioms step
end MO511399.DoublingSearch
