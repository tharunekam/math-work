import ThreeClusterTest
import ThreeEllipticAutomorphisms

open WeierstrassCurve

namespace BealCM

/-- With delta²=3 this polynomial is integral after translating the original
Frey sextic at a branch point and dividing by delta³. -/
def threeClusterChart {R : Type*} [CommRing R] (x y c δ w : R) : R :=
  δ^3*w^6+6*c*δ^2*w^5+15*c^2*δ*w^4+(20*c^3+10*x)*w^3+
    δ*(5*c^4+10*x*c)*w^2+(2*c^5+10*x*c^2+4*y)*w

theorem frey_integral_chart_at_three {R : Type*} [CommRing R]
    (x y c δ w : R) (hδ : δ^2=3) :
    freyAtThree x y (c+δ*w)=freyAtThree x y c+δ^3*threeClusterChart x y c δ w := by
  unfold freyAtThree threeClusterChart
  linear_combination -(δ*w*(2*c^5+10*x*c^2+4*y)+δ^2*w^2*(5*c^4+10*x*c))*hδ

/-- The changes U=c+delta*w and V=delta*kappa*v identify the generic
curve with the integral chart, where kappa²=delta and kappa⁴=3. -/
theorem three_cluster_chart_equation {R : Type*} [CommRing R] [IsDomain R]
    (x y c δ κ w v : R) (hc : freyAtThree x y c=0)
    (hδ : δ^2=3) (hn : δ≠0) (hκ : κ^2=δ) :
    (δ*κ*v)^2=freyAtThree x y (c+δ*w) ↔ v^2=threeClusterChart x y c δ w := by
  rw [frey_integral_chart_at_three _ _ _ _ _ hδ,hc,zero_add]
  have hp : (δ*κ*v)^2=δ^3*v^2 := by
    rw [mul_pow,mul_pow,hκ]
    ring
  rw [hp]
  exact mul_right_inj' (pow_ne_zero _ hn)

/-- The two visible coefficients of the reduced integral chart. The identities
use the residue quadratic c²+e*c=1, e²=1, derived from the sextic itself. -/
theorem three_component_coefficients {k : Type*} [Field k] [CharP k 3]
    (e y c : k) (he : e^2=1) (hc : c^2+e*c=1) :
    20*c^3+10*e=c-e ∧ 2*c^5+10*e*c^2+4*y=e+y ∧ c-e≠0 := by
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  have hc₂ : c^2=1-e*c := by linear_combination hc
  have hc₃ : c^3=2*c-e := by linear_combination (c-e)*hc+c*he
  have hc₅ : c^5=5*c-3*e := by
    calc
      c^5=c^2*c^3 := by ring
      _ = c^2*(2*c-e) := by rw [hc₃]
      _ = 2*c^3-e*c^2 := by ring
      _ = 2*(2*c-e)-e*(1-e*c) := by rw [hc₃,hc₂]
      _ = 5*c-3*e := by linear_combination c*he
  refine ⟨?_,?_,?_⟩
  · rw [hc₃]
    linear_combination (13*c-3*e)*h₃
  · rw [hc₅,hc₂]
    linear_combination (-10*c)*he+(e+y)*h₃
  · intro h
    have hce := sub_eq_zero.mp h
    subst c
    have bad : (1:k)=0 := by linear_combination hc-2*he
    exact one_ne_zero bad

/-- Coefficient reduction, expressed for any residue homomorphism. -/
theorem frey_three_chart_reduction {O k : Type*} [CommRing O] [Field k] [CharP k 3]
    (red : O →+* k) (x y c δ w : O) (hδ : red δ=0)
    (hx : (red x)^2=1) (hc : (red c)^2+red x*red c=1) :
    red (threeClusterChart x y c δ w) =
      (red c-red x)*(red w)^3+(red x+red y)*(red w) := by
  obtain ⟨hL,hM,_⟩ := three_component_coefficients (red x) (red y) (red c) hx hc
  simp [threeClusterChart,hδ,hL,hM]

/-- Smooth reduced elliptic component after x=L*w and y=L*v. -/
def threeComponentCurve {k : Type*} [Field k] (a : k) : WeierstrassCurve k :=
  ⟨0,0,0,a,0⟩

theorem three_component_transform {k : Type*} [Field k] (L M w v : k) (hL : L≠0) :
    v^2=L*w^3+M*w ↔ (L*v)^2=(L*w)^3+(L*M)*(L*w) := by
  have ha : (L*v)^2=L^2*v^2 := mul_pow _ _ _
  have hb : (L*w)^3+(L*M)*(L*w)=L^2*(L*w^3+M*w) := by ring
  rw [ha,hb]
  exact (mul_right_inj' (pow_ne_zero _ hL)).symm

theorem three_component_isElliptic {k : Type*} [Field k] [CharP k 3]
    (a : k) (ha : a≠0) : (threeComponentCurve a).IsElliptic := by
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  have hnum : (64:k)=1 := by linear_combination 21*h₃
  have hdisc : (threeComponentCurve a).Δ=-(64*a^3) := by
    simp [threeComponentCurve,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,
      WeierstrassCurve.b₆,WeierstrassCurve.b₈]
    <;> ring
  exact ⟨isUnit_iff_ne_zero.mpr (by rw [hdisc,hnum,one_mul]; exact neg_ne_zero.mpr (pow_ne_zero _ ha))⟩

theorem three_component_j {k : Type*} [Field k] [CharP k 3]
    (a : k) [(threeComponentCurve a).IsElliptic] : (threeComponentCurve a).j=0 := by
  apply (threeComponentCurve a).j_eq_zero_of_char_three
  simp [WeierstrassCurve.b₂_of_char_three,threeComponentCurve]

/-- In particular both residue clusters of any registered contradictory
3-adic triple produce actual nonsingular elliptic special-fibre charts. -/
theorem three_registered_component {k : Type*} [Field k] [CharP k 3]
    (e y c : k) (he : e^2=1) (hc : c^2+e*c=1) (hs : e+y≠0) :
    (threeComponentCurve ((c-e)*(e+y))).IsElliptic :=
  three_component_isElliptic _ (mul_ne_zero (three_component_coefficients e y c he hc).2.2 hs)

/-- Both nonzero-coefficient conditions follow from the exact signed
equation, the contrary assumption 3∤X, and the registered 3∤Z. -/
theorem signed_three_component_conditions {k : Type*} [Field k] [CharP k 3]
    (x y z : ℤ) (p : ℕ) (hx : ¬3∣x) (hz : ¬3∣z) (he : x^5+y^3=z^p) :
    (x:k)^2=1 ∧ (x:k)+(y:k)≠0 := by
  let f := ZMod.castHom (dvd_refl 3) k
  have hn : (x:ZMod 3)≠0 := fun h => hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hs : ∀ a : ZMod 3, a≠0 → a^2=1 := by decide
  have h₅ : ∀ a : ZMod 3, a^5=a := by decide
  have h₃ : ∀ a : ZMod 3, a^3=a := by decide
  have hx₅ : (x:k)^5=(x:k) := by simpa using congrArg f (h₅ (x:ZMod 3))
  have hy₃ : (y:k)^3=(y:k) := by simpa using congrArg f (h₃ (y:ZMod 3))
  constructor
  · simpa using congrArg f (hs (x:ZMod 3) hn)
  · have hp : Prime (3:ℤ) := by norm_num
    have hnxy : ¬3∣x^5+y^3 := by rw [he]; exact fun h => hz (hp.dvd_of_dvd_pow h)
    intro h
    apply hnxy
    apply (CharP.intCast_eq_zero_iff k 3 _).mp
    simpa [Int.cast_add,Int.cast_pow,hx₅,hy₃] using h

#print axioms signed_three_component_conditions
#print axioms frey_integral_chart_at_three
#print axioms three_cluster_chart_equation
#print axioms frey_three_chart_reduction
#print axioms three_component_isElliptic
#print axioms three_component_j
#print axioms three_registered_component
end BealCM
