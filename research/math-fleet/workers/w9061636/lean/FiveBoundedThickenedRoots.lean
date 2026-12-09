import FivePoleTruncation
import FiveTorsionRootSequence

open Polynomial
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower FormalPicard

/-- Any compatible system of polynomial p-th roots in the thickenings of
an odd integral double cover automatically has uniformly bounded pole
order modulo each thickening. The bound is the exact closed pole order. -/
theorem bounded_thickened_roots {R k:Type*} [CommRing R] [IsDomain R] [CommRing k] [IsDomain k]
    (q:R→+*k) (π:R) (hn:π≠0) (K:RingHom.ker q=Ideal.span {π})
    (P:R[X]) (Q:k[X]) (eq:P.map q=Q) (hp:P.natDegree=5) (hq:Q.natDegree=5)
    (m:ℕ) (hc:(m+1:doubleCover Q)≠0) (g:doubleCover P) (s:ℕ→doubleCover P)
    (hh:doubleCoverMap q P Q eq (s 0)≠0)
    (num:pole g≤(m+1)*pole (doubleCoverMap q P Q eq (s 0)))
    (roots:∀n,(scalar P π)^(n+1)∣(s n)^(m+1)-g)
    (coh:∀n,(scalar P π)^(n+1)∣s (n+1)-s n) (n:ℕ) :
    (scalar P π)^(n+1)∣s n-truncate (s n) (pole (doubleCoverMap q P Q eq (s 0))) := by
  let r:=doubleCoverMap q P Q eq
  let t:=scalar P π
  let d:=pole (r (s 0))
  have hz:q π=0:=RingHom.mem_ker.mp (by rw [K];exact Ideal.subset_span rfl)
  have rz (j:ℕ):r (t^(j+1))=0:=by simp [r,t,map_scalar,hz]
  have rs (j:ℕ):r (s j)=r (s 0):=by
    induction j with
    | zero=>rfl
    | succ j ih=>
      obtain ⟨u,hu⟩:=coh j
      have add:s (j+1)=s j+t^(j+1)*u:=by linear_combination hu
      rw [add,map_add,map_mul,rz,zero_mul,add_zero,ih]
  change t^(n+1)∣s n-truncate (s n) d
  induction n with
  | zero=>
    simpa [t,d,r] using first_high_coefficients q π K P Q eq hq (s 0) d (le_refl _)
  | succ n ih=>
    let H:=truncate (s n) d
    have hH:pole H≤d:=bound_truncate P hp _ _
    have rH:r H=r (s 0):=by
      change doubleCoverMap q P Q eq (truncate (s n) d)=r (s 0)
      rw [reduce_truncate]
      change truncate (r (s n)) d=_
      rw [rs,truncate_id Q hq _ d (le_refl _)]
    have cut:pole H≤pole (r H):=by rw [rH]; exact hH
    have ng:pole g≤(m+1)*pole (r H):=by rw [rH]; exact num
    obtain ⟨u,hu⟩:=ih
    obtain ⟨v,hv⟩:=coh n
    obtain ⟨E,hE⟩:=roots (n+1)
    have add:s (n+1)=H+t^(n+1)*(u+v):=by
      change s n-H=t^(n+1)*u at hu
      change s (n+1)-s n=t^(n+1)*v at hv
      linear_combination hu+hv
    have hd:pole (r (u+v))≤d:=by
      have corr:=bounded_root_correction q P Q eq hp hq π hn hz H g (u+v) E m n hc
        (by change r H≠0;rw [rH];exact hh) cut ng (by change (H+t^(n+1)*(u+v))^(m+1)-g=t^(n+2)*E; rw [←add]; exact hE)
      exact (show pole (r (u+v))≤pole (r H) from corr).trans (by rw [rH];exact le_rfl)
    obtain ⟨w,hw⟩:=first_high_coefficients q π K P Q eq hq (u+v) d hd
    have ex:t^(n+1)=scalar P (π^(n+1)):=by simp [t]
    have tr:truncate (s (n+1)) d=H+t^(n+1)*truncate (u+v) d:=by
      rw [add,ex,truncate_affine,truncate_id P hp H d hH]
    refine ⟨w,?_⟩
    rw [tr,add,pow_succ t (n+1)]
    change u+v-truncate (u+v) d=t*w at hw
    linear_combination (t^(n+1))*hw

#print axioms bounded_thickened_roots
end
end BealCM.FiveFibre.OddPole
