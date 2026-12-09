import FiveCoordinateRing
import Mathlib.RingTheory.Valuation.ExtendToLocalization
import Mathlib.RingTheory.Localization.FractionRing

open Polynomial
open scoped nonZeroDivisors

namespace BealCM.FiveFibre

private noncomputable def weight {k : Type*} [Field k] (b : ℕ) (p : k[X]) :=
  by
    classical
    exact if p=0 then 0 else b+2*p.natDegree

private theorem weight_add {k : Type*} [Field k] (b : ℕ) (p q : k[X]) :
    weight b (p+q)≤max (weight b p) (weight b q) := by
  classical
  by_cases hp : p=0
  · simp [hp,weight]
  by_cases hq : q=0
  · simp [hq,weight]
  by_cases hs : p+q=0
  · simp [hs,weight]
  simp only [weight,if_neg hp,if_neg hq,if_neg hs]
  have h := natDegree_add_le p q
  omega

/-- Norm-degree is the maximum of the even and odd pole weights. There
is never cancellation between the leading terms of the two coordinates. -/
theorem norm_degree_weight {k : Type*} [Field k] (c : k) (a : CurveRing c) :
    (QuadraticAlgebra.norm a).natDegree=max (weight 0 a.re) (weight 5 a.im) := by
  classical
  have hn : QuadraticAlgebra.norm a=a.re^2-(branchPolynomial c)*a.im^2 := by
    rw [QuadraticAlgebra.norm_def]; ring
  rw [hn]
  have hb : branchPolynomial c≠0 := by intro h; have hd := branch_degree c; simp [h] at hd
  by_cases hi : a.im=0
  · simp [hi,weight,natDegree_pow]
  by_cases hr : a.re=0
  · simp [hr,hi,weight,natDegree_mul hb (pow_ne_zero _ hi),natDegree_pow,branch_degree]
  have hL : (a.re^2).natDegree=2*a.re.natDegree := by simp [natDegree_pow]
  have hR : (branchPolynomial c*a.im^2).natDegree=5+2*a.im.natDegree := by
    rw [natDegree_mul hb (pow_ne_zero _ hi),branch_degree,natDegree_pow]
  simp only [weight,if_neg hi,if_neg hr,zero_add]
  rcases lt_or_gt_of_ne (show 2*a.re.natDegree≠5+2*a.im.natDegree by omega) with lt|gt
  · rw [natDegree_sub_eq_right_of_natDegree_lt (by omega),hR,max_eq_right (by omega)]
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by omega),hL,max_eq_left (by omega)]

theorem norm_degree_add_le {k : Type*} [Field k] (c : k) (a b : CurveRing c) :
    (QuadraticAlgebra.norm (a+b)).natDegree≤
      max (QuadraticAlgebra.norm a).natDegree (QuadraticAlgebra.norm b).natDegree := by
  rw [norm_degree_weight,norm_degree_weight,norm_degree_weight]
  have hr := weight_add 0 a.re b.re
  have hi := weight_add 5 a.im b.im
  change max (weight 0 (a.re+b.re)) (weight 5 (a.im+b.im)) ≤ _
  omega

noncomputable def regularInfinityValue {k : Type*} [Field k] (c : k) (a : CurveRing c) : WithTop ℤ :=
  by
    classical
    exact if a=0 then ⊤ else ((-((QuadraticAlgebra.norm a).natDegree : ℤ)):WithTop ℤ)

noncomputable def ringInfinity {k : Type*} [Field k] (c : k) : AddValuation (CurveRing c) (WithTop ℤ) := by
  classical
  apply AddValuation.of (regularInfinityValue c)
  · simp [regularInfinityValue]
  · simp [regularInfinityValue]
  · intro a b
    by_cases ha : a=0
    · simp [ha,regularInfinityValue]
    by_cases hb : b=0
    · simp [hb,regularInfinityValue]
    by_cases hs : a+b=0
    · simp [hs,regularInfinityValue]
    simp only [regularInfinityValue,if_neg ha,if_neg hb,if_neg hs]
    have h := norm_degree_add_le c a b
    rcases le_total (QuadraticAlgebra.norm a).natDegree (QuadraticAlgebra.norm b).natDegree with hl|hr
    · exact le_trans (min_le_right _ _) (WithTop.coe_le_coe.mpr (by omega))
    · exact le_trans (min_le_left _ _) (WithTop.coe_le_coe.mpr (by omega))
  · intro a b
    by_cases ha : a=0
    · simp [ha,regularInfinityValue]
    by_cases hb : b=0
    · simp [hb,regularInfinityValue]
    have na : QuadraticAlgebra.norm a≠0 := fun h => ha (norm_zero_point c a h)
    have nb : QuadraticAlgebra.norm b≠0 := fun h => hb (norm_zero_point c b h)
    simp [regularInfinityValue,ha,hb,mul_ne_zero ha hb,map_mul,natDegree_mul na nb,
      neg_add,WithTop.coe_add]

private theorem infinity_support {k : Type*} [Field k] (c : k) :
    (CurveRing c)⁰ ≤ (AddValuation.toValuation (ringInfinity c)).supp.primeCompl := by
  intro a ha
  change regularInfinityValue c a ≠ ⊤
  simp [regularInfinityValue,nonZeroDivisors.ne_zero ha]

/-- The infinity valuation is explicitly constructed on the entire function
field by extending the coordinate-ring valuation. -/
noncomputable def infinityPlace {k : Type*} [Field k] (c : k) :
    AddValuation (FractionRing (CurveRing c)) (WithTop ℤ) :=
  AddValuation.ofValuation ((AddValuation.toValuation (ringInfinity c)).extendToLocalization
    (infinity_support c) (FractionRing (CurveRing c)))

theorem infinityPlace_regular {k : Type*} [Field k] (c : k) (a : CurveRing c) :
    infinityPlace c (algebraMap _ _ a)=regularInfinityValue c a := by
  change OrderDual.ofDual (Multiplicative.toAdd
      ((AddValuation.toValuation (ringInfinity c)).extendToLocalization
        (infinity_support c) (FractionRing (CurveRing c)) (algebraMap _ _ a))) = _
  rw [Valuation.extendToLocalization_apply_map_apply]
  rfl

theorem infinityPlace_coordinates {k : Type*} [Field k] (c : k) :
    (∀ a:k, a≠0 → infinityPlace c (algebraMap _ _ (constantMap c a))=0) ∧
    infinityPlace c (algebraMap _ _ (fibreX c))=((-2:ℤ):WithTop ℤ) ∧
    infinityPlace c (algebraMap _ _ (fibreY c))=((-5:ℤ):WithTop ℤ) := by
  have hX : fibreX c≠0 := by intro h; have := congrArg QuadraticAlgebra.re h; simp [fibreX] at this
  have hY : fibreY c≠0 := by intro h; have := congrArg QuadraticAlgebra.im h; simp [fibreY] at this
  refine ⟨?_,?_,?_⟩
  · intro a ha
    rw [infinityPlace_regular]
    have hn : constantMap c a≠0 := by intro h; apply ha; apply (constantMap c).injective; simpa using h
    simp [regularInfinityValue,hn,norm_degree_weight,weight,constantMap,ha]
  · simp [infinityPlace_regular,regularInfinityValue,hX,norm_degree_weight,weight,fibreX]
  · simp [infinityPlace_regular,regularInfinityValue,hY,norm_degree_weight,weight,fibreY]

#print axioms norm_degree_weight
#print axioms ringInfinity
#print axioms infinityPlace_coordinates
end BealCM.FiveFibre
