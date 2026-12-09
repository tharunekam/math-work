import FiveFiniteDivisorDegree
import FiveInfinityChart
import Mathlib.Algebra.Polynomial.EraseLead

open Polynomial

namespace BealCM.FiveFibre

/-- For a coordinate x with a double pole, the leading term of every
nonzero polynomial in x has strictly smaller valuation than every other
term. -/
theorem polynomial_pole {k K : Type*} [Field k] [Field K]
    (ν : AddValuation K (WithTop ℤ)) (g : k[X]→+*K)
    (hc : ∀ a:k, a≠0 → ν(g (C a))=0) (hx : ν(g X)=((-2:ℤ):WithTop ℤ))
    (P : k[X]) (hp : P≠0) : ν(g P)=((-2*(P.natDegree:ℤ):ℤ):WithTop ℤ) := by
  have hlead : ν(g (C P.leadingCoeff*X^P.natDegree))=((-2*(P.natDegree:ℤ):ℤ):WithTop ℤ) := by
    rw [map_mul,map_pow,ν.map_mul,ν.map_pow,hc _ (leadingCoeff_ne_zero.mpr hp),hx,zero_add,
      ← WithTop.coe_nsmul]
    norm_num [nsmul_eq_mul,mul_comm]
  have hsum := congrArg g P.eraseLead_add_C_mul_X_pow
  rw [map_add] at hsum
  rw [←hsum]
  by_cases he : P.eraseLead=0
  · simpa [he] using hlead
  have hlt := P.eraseLead_natDegree_lt_or_eraseLead_eq_zero.resolve_right he
  have hsmall := polynomial_pole ν g hc hx P.eraseLead he
  have cmp : ν(g (C P.leadingCoeff*X^P.natDegree)) < ν(g P.eraseLead) := by
    rw [hlead,hsmall]
    exact WithTop.coe_lt_coe.mpr (by omega)
  rw [ν.map_add_eq_of_lt_right cmp,hlead]
termination_by P.natDegree

private theorem sign_of_unequal {K : Type*} [Field K] (ν : AddValuation K (WithTop ℤ))
    {a b : K} (h : ν a≠ν b) : ν(a+b)=ν(a-b) := by
  rcases lt_or_gt_of_ne h with hl|hg
  · rw [ν.map_add_eq_of_lt_left hl,sub_eq_add_neg,ν.map_add_eq_of_lt_left (by simpa using hl)]
  · rw [ν.map_add_eq_of_lt_right hg,sub_eq_add_neg,ν.map_add_eq_of_lt_right (by simpa using hg),ν.map_neg]

/-- Hyperelliptic conjugation preserves pole order at the unique infinity.
The polynomial part has even pole order and the y-part odd pole order, so
their leading terms cannot cancel. -/
theorem star_preserves_pole {k K : Type*} [Field k] [Field K] (c : k)
    (ν : AddValuation K (WithTop ℤ)) (f : CurveRing c→+* K)
    (hc : ∀ a:k, a≠0 → ν(f (constantMap c a))=0)
    (hx : ν(f (fibreX c))=((-2:ℤ):WithTop ℤ)) (hy : ν(f (fibreY c))=((-5:ℤ):WithTop ℤ))
    (a : CurveRing c) : ν(f a)=ν(f (star a)) := by
  let g := f.comp (algebraMap k[X] (CurveRing c))
  have decomp : f a=g a.re+g a.im*f (fibreY c) := by
    change f a=f _+f _*f _
    rw [←map_mul,←map_add]
    congr 1
    ext <;> simp [fibreY]
  have starcomp : f (star a)=g a.re-g a.im*f (fibreY c) := by
    change f (star a)=f _-f _*f _
    rw [←map_mul,←map_sub]
    congr 1
    ext <;> simp [fibreY,star]
  rw [decomp,starcomp]
  by_cases hr : a.re=0
  · simp [hr,g]
  by_cases hi : a.im=0
  · simp [hi,g]
  apply sign_of_unequal
  rw [polynomial_pole ν g hc hx a.re hr,ν.map_mul,polynomial_pole ν g hc hx a.im hi,hy,
    ←WithTop.coe_add]
  exact fun h => by have := WithTop.coe_injective h; omega

/-- Principal-divisor degree zero on the actual two-chart model. The affine
zero multiplicities are those from Dedekind ideal factorization. -/
theorem projective_principal_degree_zero {k K : Type*} [Field k] [Field K] [CharP k 5] [IsAlgClosed k]
    (c : k) (ν : AddValuation K (WithTop ℤ)) (f : CurveRing c→+*K)
    (hc : ∀ a:k, a≠0 → ν(f (constantMap c a))=0)
    (hx : ν(f (fibreX c))=((-2:ℤ):WithTop ℤ)) (hy : ν(f (fibreY c))=((-5:ℤ):WithTop ℤ))
    (a : CurveRing c) (ha : a≠0) :
    letI := geometric_curve_dedekind c
    ν(f a) = ((-((UniqueFactorizationMonoid.normalizedFactors (Ideal.span {a})).card : ℤ)):WithTop ℤ) := by
  haveI := geometric_curve_dedekind c
  let g := f.comp (algebraMap k[X] (CurveRing c))
  have hn : QuadraticAlgebra.norm a≠0 := fun h => ha (norm_zero_point c a h)
  have z := polynomial_pole ν g hc hx (QuadraticAlgebra.norm a) hn
  change ν(f (algebraMap k[X] (CurveRing c) (QuadraticAlgebra.norm a)))=_ at z
  rw [QuadraticAlgebra.algebraMap_norm_eq_mul_star,map_mul,ν.map_mul,
    ←star_preserves_pole c ν f hc hx hy a] at z
  have hfinite : ν(f a)≠⊤ := by intro h; simp [h] at z
  let d := (ν(f a)).untop hfinite
  have hd : (d:WithTop ℤ)=ν(f a) := WithTop.coe_untop _ _
  rw [←hd,←WithTop.coe_add] at z
  have zz := WithTop.coe_injective z
  rw [←hd,finite_zeros_eq_norm_degree c a ha]
  exact congrArg (fun n:ℤ => (n:WithTop ℤ)) (by omega)

#print axioms polynomial_pole
#print axioms star_preserves_pole
#print axioms projective_principal_degree_zero
end BealCM.FiveFibre
