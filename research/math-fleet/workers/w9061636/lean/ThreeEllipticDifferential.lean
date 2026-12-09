import ThreeEllipticClusterChart
import Mathlib.RingTheory.Kaehler.Basic

namespace BealCM

/-- The differential dx/y as an element of the universal module of Kähler
differentials of a function field. -/
noncomputable def chartDifferential (k : Type*) {A : Type*} [Field k] [Field A] [Algebra k A]
    (x y : A) : Ω[A⁄k] := y⁻¹ • KaehlerDifferential.D k A x

/-- The scaled Frey and elliptic coordinates identify the actual differentials
dX/Y=kappa*dU/V. The identity is in the module of differentials, so it
also accounts for translations of the chosen branch centre. -/
theorem three_generic_chart_differential {k A : Type*} [Field k] [Field A] [Algebra k A]
    (c δ κ L : k) (w v : A) (hδ : δ≠0) (hκ : κ≠0) (hL : L≠0) (hv : v≠0) :
    chartDifferential k (algebraMap k A L*w) (algebraMap k A L*v) =
      algebraMap k A κ • chartDifferential k
        (algebraMap k A c+algebraMap k A δ*w)
        (algebraMap k A δ*algebraMap k A κ*v) := by
  let D := KaehlerDifferential.D k A
  have hlinear (a : k) : D (algebraMap k A a*w)=algebraMap k A a • D w := by
    simp [D,Derivation.leibniz]
  have htrans : D (algebraMap k A c+algebraMap k A δ*w)=algebraMap k A δ • D w := by
    rw [map_add,hlinear,D.map_algebraMap,zero_add]
  change (algebraMap k A L*v)⁻¹ • D (algebraMap k A L*w)=
    algebraMap k A κ • (algebraMap k A δ*algebraMap k A κ*v)⁻¹ •
      D (algebraMap k A c+algebraMap k A δ*w)
  rw [hlinear,htrans,smul_smul,smul_smul,smul_smul]
  congr 1
  have hδ' : algebraMap k A δ≠0 := fun h => hδ ((algebraMap k A).injective (by simpa using h))
  have hκ' : algebraMap k A κ≠0 := fun h => hκ ((algebraMap k A).injective (by simpa using h))
  have hL' : algebraMap k A L≠0 := fun h => hL ((algebraMap k A).injective (by simpa using h))
  field_simp

/-- A conjugate centre in the same cluster maps to a two-torsion point on
the reduced elliptic chart. It is this translation that occurs in the
formula for the geometric inertia action. -/
theorem three_centre_translation_root {O k : Type*} [CommRing O] [IsDomain O]
    [Field k] [CharP k 3] (red : O →+* k) (x y c δ v : O)
    (hδ : δ^2=3) (hδn : δ≠0) (hδ₀ : red δ=0) (hc : freyAtThree x y c=0)
    (hc' : freyAtThree x y (c+δ*v)=0) (he : (red x)^2=1) (hw : (red c)^2+red x*red c=1) :
    let L := red c-red x
    let a := L*(red x+red y)
    (L*red v)^3+a*(L*red v)=0 := by
  dsimp only
  have H := frey_integral_chart_at_three x y c δ v hδ
  rw [hc',hc,zero_add] at H
  have hzero : threeClusterChart x y c δ v=0 :=
    (mul_eq_zero.mp H.symm).resolve_left (pow_ne_zero _ hδn)
  have h := congrArg red hzero
  rw [frey_three_chart_reduction red x y c δ v hδ₀ he hw,map_zero] at h
  linear_combination (red c-red x)^2*h

/-- Quartic scaling and any translated root give a genuine automorphism of
the smooth affine special component. -/
theorem three_chart_inertia_action {k : Type*} [Field k] [CharP k 3]
    (u a b x y : k) (hu : u^4=1) (hb : b^3+a*b=0) (hp : y^2=x^3+a*x) :
    (u^3*y)^2=(u^2*x+b)^3+a*(u^2*x+b) := by
  rw [add_pow_char,mul_pow,mul_pow]
  have hu6 : u^6=u^2 := by linear_combination u^2*hu
  calc
    (u^3)^2*y^2 = u^6*(x^3+a*x) := by rw [hp]; ring
    _ = (u^2)^3*x^3+b^3+a*(u^2*x+b) := by
      linear_combination a*x*hu6-hb

/-- Under x'=u²x+b, y'=u³y, the actual elliptic differential transforms
by u⁻¹. In the Frey chart u=(gamma(kappa)/kappa)⁻¹. -/
theorem three_chart_inertia_differential {k A : Type*} [Field k] [Field A] [Algebra k A]
    (u b : k) (x y : A) (hu : u≠0) (hy : y≠0) :
    chartDifferential k ((algebraMap k A u)^2*x+algebraMap k A b) ((algebraMap k A u)^3*y) =
      (algebraMap k A u)⁻¹ • chartDifferential k x y := by
  let D := KaehlerDifferential.D k A
  have hm : D ((algebraMap k A u)^2*x+algebraMap k A b)=(algebraMap k A u)^2 • D x := by
    rw [← map_pow,map_add,Derivation.leibniz,D.map_algebraMap,D.map_algebraMap]
    simp
  unfold chartDifferential
  rw [show KaehlerDifferential.D k A ((algebraMap k A u)^2*x+algebraMap k A b)=_ from hm]
  rw [smul_smul,smul_smul]
  congr 1
  have hu' : algebraMap k A u≠0 := fun h => hu ((algebraMap k A).injective (by simpa using h))
  field_simp

#print axioms three_generic_chart_differential
#print axioms three_centre_translation_root
#print axioms three_chart_inertia_action
#print axioms three_chart_inertia_differential
end BealCM
