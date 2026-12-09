import FiveHorizontalNormDegree
import FiveOddDomain
import FiveAffineChartUnits
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

open Polynomial
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower FormalPicard

/-- On the reduced affine odd chart all units are scalar constants.
A principal ideal power whose closed ideal is principal can therefore be
normalized by a single integral scalar unit. -/
theorem normalize_closed_generator {R k:Type*} [CommRing R] [IsDomain R] [Field k]
    (q:R→+*k) (sur:Function.Surjective q) [IsLocalHom q] (P:R[X]) (Q:k[X]) (eq:P.map q=Q)
    (hq:Q.natDegree=5) (I:Ideal (doubleCover P)) (g:doubleCover P) (p:ℕ)
    (h:doubleCover Q) (gen:I^p=Ideal.span {g}) (cl:I.map (doubleCoverMap q P Q eq)=Ideal.span {h}) :
    ∃(r:R) (a:doubleCover P),IsUnit r ∧ a∈I ∧ doubleCoverMap q P Q eq a=h ∧
      I^p=Ideal.span {g*scalar P r} ∧ h^p=doubleCoverMap q P Q eq (g*scalar P r) := by
  let f:=doubleCoverMap q P Q eq
  haveI : IsDomain (doubleCover Q):=odd_chart_domain Q hq
  obtain ⟨a,ha,ea⟩:=(Ideal.mem_map_iff_of_surjective f (doubleCoverMap_surjective q sur P Q eq)).mp
    (show h∈I.map f by rw [cl];exact Ideal.subset_span rfl)
  have ideals:Ideal.span {f g}=Ideal.span {h^p}:=by
    calc Ideal.span {f g}=(I^p).map f:=by rw [gen,Ideal.map_span,Set.image_singleton]
         _=Ideal.span {h^p}:=by rw [Ideal.map_pow,cl,Ideal.span_singleton_pow]
  obtain ⟨v,hv⟩:=Ideal.span_singleton_eq_span_singleton.mp ideals
  obtain ⟨b,hb,eb⟩:=hyperelliptic_unit_constant Q hq (v:doubleCover Q) v.isUnit
  obtain ⟨r,er⟩:=sur b
  have ur:IsUnit r:=(isUnit_map_iff q r).mp (by rw [er];exact isUnit_iff_ne_zero.mpr hb)
  refine ⟨r,a,ur,ha,ea,?_,?_⟩
  · rw [gen,Ideal.span_singleton_mul_right_unit (ur.map (scalar P))]
  · rw [map_mul,map_scalar,er]
    change h^p=f g*algebraMap k[X] (doubleCover Q) (C b)
    rw [←eb]
    exact hv.symm

/-- A prime-to-residue-characteristic torsion relation with a monic
horizontal conjugate projection and principal closed specialization has
an actual principal p-th power generator in the original integral chart. -/
theorem integral_root_of_closed_principality {R k:Type*} [CommRing R] [IsDomain R] [Field k]
    (q:R→+*k) (sur:Function.Surjective q) [IsLocalHom q] (π:R) (hn:π≠0)
    (K:RingHom.ker q=Ideal.span {π}) [IsAdicComplete (Ideal.span ({π}:Set R)) R]
    (P:R[X]) (Q:k[X]) (eq:P.map q=Q) (hp:P.natDegree=5) (hq:Q.natDegree=5) (m:ℕ)
    (pu:IsUnit (m+1:R)) (I:Ideal (doubleCover P)) (g:doubleCover P) (H:R[X]) (mon:H.Monic)
    (gen:I^(m+1)=Ideal.span {g})
    (pair:I*(I.map (starRingEnd (doubleCover P)))=Ideal.span {algebraMap R[X] (doubleCover P) H})
    (h:doubleCover Q) (hh:h≠0) (cl:I.map (doubleCoverMap q P Q eq)=Ideal.span {h}) :
    ∃G:doubleCover P,I^(m+1)=Ideal.span {G^(m+1)} := by
  let f:=doubleCoverMap q P Q eq
  haveI : IsDomain (doubleCover Q):=odd_chart_domain Q hq
  obtain ⟨b,a,_,ha,ea,span,rel⟩:=normalize_closed_generator q sur P Q eq hq I g (m+1) h gen cl
  let g':=g*scalar P b
  have nz:f g'≠0:=by rw [←rel];exact pow_ne_zero _ hh
  have hpole:=horizontal_numerator_bound q P Q eq hq H mon I g' (m+1) span pair nz h rel
  obtain ⟨u,hu,ru⟩:=principal_power_factor f I g' a (m+1) ha nz span (by rw [ea]; exact rel)
  have ker:f (u-1)=0:=by rw [map_sub,ru,map_one,sub_self]
  obtain ⟨ar,ai⟩:=(doubleCoverMap_kernel q P Q eq _).mp ker
  have du:scalar P π∣u-1:=(scalar_dvd_iff_coeff P _ _).mpr
    ⟨fun j=>Ideal.mem_span_singleton.mp (K ▸ RingHom.mem_ker.mpr (ar j)),
     fun j=>Ideal.mem_span_singleton.mp (K ▸ RingHom.mem_ker.mpr (ai j))⟩
  have ord:IsUnit (m+1:doubleCover P):=by simpa using pu.map (scalar P)
  have res:IsUnit (m+1:doubleCover Q):=by simpa using ord.map f
  obtain ⟨v,ev⟩:=ord
  let c:doubleCover P:=↑v⁻¹
  have inv:(m+1:doubleCover P)*c=1:=by rw [←ev];simp [c]
  obtain ⟨G,eG⟩:=root_of_torsion_relation q π hn K P Q eq hp hq m res.ne_zero g' a u c
    (by change f a≠0;rw [ea];exact hh) (by change pole g'≤(m+1)*pole (f a);rw [ea,hpole]) hu du inv
  exact ⟨G,by rw [eG];exact span⟩

#print axioms normalize_closed_generator
#print axioms integral_root_of_closed_principality
end
end BealCM.FiveFibre.OddPole
