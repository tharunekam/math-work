import FiveProjectivePicZero

open scoped nonZeroDivisors

namespace BealCM.FiveFibre

private noncomputable def regularUnit {R : Type*} [CommRing R] [IsDomain R] (a : R) (ha : a≠0) :
    (FractionRing R)ˣ := Units.mk0 (algebraMap R (FractionRing R) a)
      (by intro h; apply ha; apply IsFractionRing.injective R (FractionRing R); simpa using h)

private theorem principal_regular_eq {R : Type*} [CommRing R] [IsDedekindDomain R] (a : R) (ha : a≠0) :
    toPrincipalIdeal R (FractionRing R) (regularUnit a ha)=
      FractionalIdeal.mk0 (FractionRing R) ⟨Ideal.span {a},mem_nonZeroDivisors_of_ne_zero (by simpa using ha)⟩ := by
  apply Units.ext
  rw [coe_toPrincipalIdeal,FractionalIdeal.coe_mk0,FractionalIdeal.coeIdeal_span_singleton]
  rfl

/-- For a regular function, the infinity valuation supplied by the actual
chart equals the negative affine degree of its principal fractional ideal. -/
theorem infinity_on_regular_principal {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c : k) (ν : AddValuation (FractionRing (CurveRing c)) (WithTop ℤ))
    (hc : ∀ a:k, a≠0 → ν(algebraMap _ _ (constantMap c a))=0)
    (hx : ν(algebraMap _ _ (fibreX c))=((-2:ℤ):WithTop ℤ))
    (hy : ν(algebraMap _ _ (fibreY c))=((-5:ℤ):WithTop ℤ)) (a : CurveRing c) (ha : a≠0) :
    letI := geometric_curve_dedekind c
    ν(algebraMap _ _ a)=((-(finiteDivisorDegree (toPrincipalIdeal _ _ (regularUnit a ha))).toAdd:ℤ):WithTop ℤ) := by
  haveI := geometric_curve_dedekind c
  rw [principal_regular_eq a ha]
  change _=((-((integralDivisorDegree ⟨Ideal.span {a},_⟩).toAdd):ℤ):WithTop ℤ)
  rw [integral_degree_is_factor_count]
  exact projective_principal_degree_zero c ν _ hc hx hy a ha

/-- The equality holds for every rational function as well. Writing it as
a quotient of regular functions and using additivity of the place valuation
cancels the denominator on both sides. This identifies the completion's
principal relations with the genuine principal divisors of the curve. -/
theorem infinity_on_every_principal {k : Type*} [Field k] [CharP k 5] [IsAlgClosed k]
    (c : k) (ν : AddValuation (FractionRing (CurveRing c)) (WithTop ℤ))
    (hc : ∀ a:k, a≠0 → ν(algebraMap _ _ (constantMap c a))=0)
    (hx : ν(algebraMap _ _ (fibreX c))=((-2:ℤ):WithTop ℤ))
    (hy : ν(algebraMap _ _ (fibreY c))=((-5:ℤ):WithTop ℤ)) (z : (FractionRing (CurveRing c))ˣ) :
    letI := geometric_curve_dedekind c
    ν(z:FractionRing (CurveRing c)) =
      ((-(finiteDivisorDegree (toPrincipalIdeal _ _ z)).toAdd:ℤ):WithTop ℤ) := by
  haveI := geometric_curve_dedekind c
  let R := CurveRing c
  let K := FractionRing R
  obtain ⟨a,b,hb,hab⟩ := IsFractionRing.div_surjective R (z:K)
  have bn : b≠0 := nonZeroDivisors.ne_zero hb
  have an : a≠0 := by intro h; rw [h,map_zero,zero_div] at hab; exact z.ne_zero hab.symm
  have bz : algebraMap R K b≠0 := (regularUnit b bn).ne_zero
  have hz : z*regularUnit b bn=regularUnit a an := by
    apply Units.ext
    exact (eq_div_iff bz).mp hab.symm
  have hv := congrArg (fun u:Kˣ => ν(u:K)) hz
  change ν((z:K)*algebraMap R K b)=ν(algebraMap R K a) at hv
  rw [ν.map_mul,infinity_on_regular_principal c ν hc hx hy b bn,
    infinity_on_regular_principal c ν hc hx hy a an] at hv
  have hd := congrArg (fun u:Kˣ => (finiteDivisorDegree (toPrincipalIdeal R K u)).toAdd) hz
  simp only [map_mul,Multiplicative.toAdd_mul] at hd
  have hfinite : ν(z:K)≠⊤ := by intro h; simp [h] at hv
  let n := (ν(z:K)).untop hfinite
  have he : (n:WithTop ℤ)=ν(z:K) := WithTop.coe_untop _ _
  rw [←he,←WithTop.coe_add] at hv
  rw [←he]
  have := WithTop.coe_injective hv
  exact congrArg (fun x:ℤ => (x:WithTop ℤ)) (by omega)

#print axioms infinity_on_regular_principal
#print axioms infinity_on_every_principal
end BealCM.FiveFibre
