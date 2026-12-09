import FiveHorizontalTorsionRoot
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

open Polynomial UniqueFactorizationMonoid
namespace BealCM.FiveFibre.OddPole
noncomputable section
open IntegralTower FormalPicard

/-- Taking a positive integer power is injective on the integral ideals
of any Dedekind domain, including the zero ideal. -/
theorem dedekind_ideal_power_cancel {A:Type*} [CommRing A] [IsDedekindDomain A]
    (I J:Ideal A) (m:ℕ) (h:I^(m+1)=J^(m+1)) : I=J := by
  classical
  by_cases hi:I=0
  · simpa [hi] using h
  by_cases hj:J=0
  · simpa [hj] using h
  have e:=congrArg normalizedFactors h
  rw [normalizedFactors_pow,normalizedFactors_pow] at e
  have count (T:Multiset (Ideal A)) (a:Ideal A) (n:ℕ) :
      (n • T).count a=n*T.count a:=by
    induction n with
    | zero=>simp
    | succ n ih=>simp [succ_nsmul,Multiset.count_add,ih,Nat.succ_mul]
  have same:normalizedFactors I=normalizedFactors J:=by
    apply Multiset.ext.mpr
    intro a
    have H:=congrArg (Multiset.count a) e
    rw [count,count] at H
    exact Nat.eq_of_mul_eq_mul_left (by omega) H
  exact (Ideal.prod_normalizedFactors_eq_self hi).symm.trans
    ((congrArg Multiset.prod same).trans (Ideal.prod_normalizedFactors_eq_self hj))

/-- An integral principal-power root gives a principal ideal on any
Dedekind generic fibre. In particular a closed-principal prime-to-5
horizontal divisor cannot yield a nontrivial generic class. -/
theorem horizontal_generic_principal {R k D:Type*} [CommRing R] [IsDomain R] [Field k]
    [CommRing D] [IsDedekindDomain D] (q:R→+*k) (sur:Function.Surjective q) [IsLocalHom q]
    (π:R) (hn:π≠0) (K:RingHom.ker q=Ideal.span {π})
    [IsAdicComplete (Ideal.span ({π}:Set R)) R]
    (P:R[X]) (Q:k[X]) (eq:P.map q=Q) (hp:P.natDegree=5) (hq:Q.natDegree=5)
    (m:ℕ) (pu:IsUnit (m+1:R)) (I:Ideal (doubleCover P)) (g:doubleCover P)
    (H:R[X]) (mon:H.Monic) (gen:I^(m+1)=Ideal.span {g})
    (pair:I*(I.map (starRingEnd (doubleCover P)))=Ideal.span {algebraMap R[X] (doubleCover P) H})
    (h:doubleCover Q) (hh:h≠0) (cl:I.map (doubleCoverMap q P Q eq)=Ideal.span {h})
    (f:doubleCover P→+*D) : ∃x:D,I.map f=Ideal.span {x} := by
  obtain ⟨G,eG⟩:=integral_root_of_closed_principality q sur π hn K P Q eq hp hq m pu I g H mon
    gen pair h hh cl
  refine ⟨f G,dedekind_ideal_power_cancel _ _ m ?_⟩
  rw [←Ideal.map_pow,eG,Ideal.map_span,Set.image_singleton,map_pow,Ideal.span_singleton_pow]

#print axioms dedekind_ideal_power_cancel
#print axioms horizontal_generic_principal
end
end BealCM.FiveFibre.OddPole
