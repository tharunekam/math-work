import FivePoleBaseChange
import FiveThickenedGenerators

open Polynomial
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower FormalPicard

theorem map_scalar {R k:Type*} [CommRing R] [CommRing k] (q:R→+*k)
    (P:R[X]) (Q:k[X]) (eq:P.map q=Q) (c:R) :
    doubleCoverMap q P Q eq (scalar P c)=scalar Q (q c) := by
  apply QuadraticAlgebra.ext <;> simp [doubleCoverMap,scalar]

/-- A first-order root correction on the closed odd fibre stays below the pole
order of the original root, provided the integral numerator has the expected
pole order. All error terms live in the ordinary affine coordinate ring. -/
theorem bounded_root_correction {R k:Type*} [CommRing R] [IsDomain R]
    [CommRing k] [IsDomain k] (q:R→+*k) (P:R[X]) (Q:k[X]) (eq:P.map q=Q)
    (hp:P.natDegree=5) (hq:Q.natDegree=5) (π:R) (hn:π≠0) (hz:q π=0)
    (H g v E:doubleCover P) (m n:ℕ)
    (hc:(m+1:doubleCover Q)≠0) (hh:doubleCoverMap q P Q eq H≠0)
    (cut:pole H≤pole (doubleCoverMap q P Q eq H))
    (num:pole g≤(m+1)*pole (doubleCoverMap q P Q eq H))
    (err:(H+scalar P π^(n+1)*v)^(m+1)-g=scalar P π^(n+2)*E) :
    pole (doubleCoverMap q P Q eq v)≤pole (doubleCoverMap q P Q eq H) := by
  let r:=doubleCoverMap q P Q eq
  let a:=scalar P π^(n+1)
  have ra:r a=0:=by simp [a,r,map_scalar,hz]
  have rπ:r (scalar P π)=0:=by simp [r,map_scalar,hz]
  obtain ⟨w,hw⟩:=power_first_order H a v m
  let z:doubleCover P:=((m+1:doubleCover P)*H^m*v+a*w)-scalar P π*E
  have ex:g-H^(m+1)=a*z:=by
    change (H+a*v)^(m+1)-g=_ at err
    rw [hw,pow_succ (scalar P π) (n+1)] at err
    change _=a*scalar P π*E at err
    dsimp only [z]
    linear_combination -err
  have redz:r z=(m+1:doubleCover Q)*(r H)^m*r v:=by
    simp [z,ra,rπ]
  have az:pole (a*z)=pole z:=by
    change pole ((scalar P π)^(n+1)*z)=_
    rw [←map_pow,pole_scalar_mul P _ (pow_ne_zero _ hn)]
  have up:pole z≤(m+1)*pole (r H):=by
    rw [←az,←ex]
    exact pole_sub_bound P hp _ _ _ num (by rw [pole_pow]; exact Nat.mul_le_mul_left _ cut)
  apply correction_weight Q hq (m+1) (r H) (r v) hc hh m
  rw [←redz]
  exact (pole_reduce_le q P Q eq hp hq z).trans up

#print axioms bounded_root_correction
end
end BealCM.FiveFibre.OddPole
