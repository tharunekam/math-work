import FiveCoordinateRing
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas

open Polynomial

namespace BealCM.FiveFibre
noncomputable section

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private def substPoly {k : Type*} [Field k] (g : k[X]) : k[X] →+* k[X] where
  toFun f := f.comp g
  map_zero' := by simp
  map_one' := by simp
  map_add' := by intro f h; simp
  map_mul' := by intro f h; simp

/-- Substitute a polynomial for x and multiply y by a scalar polynomial.
The congruence on the branch polynomial is the exact condition for this to
be a homomorphism of the affine curve ring. -/
def curveSubst {k : Type*} [Field k] (c : k) (g e : k[X])
    (he : (branchPolynomial c).comp g=e^2*branchPolynomial c) :
    CurveRing c →+* CurveRing c where
  toFun f := ⟨(substPoly g) f.re, e*(substPoly g) f.im⟩
  map_zero' := by apply QuadraticAlgebra.ext <;> simp
  map_one' := by
    apply QuadraticAlgebra.ext
    · change (substPoly g) 1 = 1
      exact map_one (substPoly g)
    · change e * (substPoly g) 0 = 0
      rw [map_zero, mul_zero]
  map_add' f h := by apply QuadraticAlgebra.ext <;> simp [mul_add]
  map_mul' f h := by
    have hcoeff : (substPoly g) (branchPolynomial c)=e^2*branchPolynomial c := he
    apply QuadraticAlgebra.ext <;> simp [QuadraticAlgebra.re_mul,QuadraticAlgebra.im_mul,hcoeff] <;> ring

private theorem five_shift_branch {k : Type*} [Field k] [CharP k 5]
    (c t : k) (ht : t^5=t) :
    (branchPolynomial c).comp (X+C t)=(1:k[X])^2*branchPolynomial c := by
  haveI : CharP k[X] 5 := charP_of_injective_ringHom Polynomial.C_injective 5
  simp [branchPolynomial,add_pow_char,←map_pow,ht]
  <;> ring

private theorem five_reflect_branch {k : Type*} [Field k] [CharP k 5]
    (c r i : k) (hr : r^5-r= -2*c) (hi : i^2= -1) :
    (branchPolynomial c).comp (C r-X)=(C i)^2*branchPolynomial c := by
  haveI : CharP k[X] 5 := charP_of_injective_ringHom Polynomial.C_injective 5
  have hr' := congrArg (Polynomial.C : k→+*k[X]) hr
  simp only [map_sub,map_mul,map_pow,map_neg,map_ofNat] at hr'
  rw [←map_pow,hi,map_neg,map_one]
  simp [branchPolynomial,sub_pow_char]
  <;> linear_combination hr'

def wildShift {k : Type*} [Field k] [CharP k 5] (c t : k) (ht : t^5=t) :=
  curveSubst c (X+C t) 1 (five_shift_branch c t ht)

def tameReflect {k : Type*} [Field k] [CharP k 5] (c r i : k)
    (hr : r^5-r= -2*c) (hi : i^2= -1) :=
  curveSubst c (C r-X) (C i) (five_reflect_branch c r i hr hi)

theorem wildShift_coordinates {k : Type*} [Field k] [CharP k 5] (c t : k) (ht : t^5=t) :
    wildShift c t ht (fibreX c)=fibreX c+constantMap c t ∧
    wildShift c t ht (fibreY c)=fibreY c ∧
    ∀ a : k, wildShift c t ht (constantMap c a)=constantMap c a := by
  refine ⟨?_,?_,?_⟩
  · apply QuadraticAlgebra.ext <;> simp [wildShift,curveSubst,substPoly,fibreX,constantMap]
  · apply QuadraticAlgebra.ext <;> simp [wildShift,curveSubst,substPoly,fibreY]
  · intro a
    apply QuadraticAlgebra.ext <;> simp [wildShift,curveSubst,substPoly,constantMap]

theorem shift_then_opposite {k : Type*} [Field k] [CharP k 5]
    (c t : k) (ht : t^5=t) (hnt : (-t)^5= -t) (f : CurveRing c) :
    wildShift c (-t) hnt (wildShift c t ht f)=f := by
  have cancel (P : k[X]) : (P.comp (X+C t)).comp (X+C (-t))=P := by
    rw [Polynomial.comp_assoc]
    simp
  apply QuadraticAlgebra.ext
  · exact cancel f.re
  · change (1 : k[X]) * ((1 : k[X]) * f.im.comp (X + C t)).comp (X + C (-t)) = f.im
    simpa only [one_mul] using cancel f.im

theorem wildShift_injective {k : Type*} [Field k] [CharP k 5] (c t : k) (ht : t^5=t) :
    Function.Injective (wildShift c t ht) := by
  have hnt : (-t)^5= -t := by
    calc
      (-t) ^ 5 = -(t ^ 5) := by ring
      _ = -t := congrArg Neg.neg ht
  exact Function.LeftInverse.injective (shift_then_opposite c t ht hnt)

theorem wildShift_add {k : Type*} [Field k] [CharP k 5] (c s t : k)
    (hs : s^5=s) (ht : t^5=t) (hst : (s+t)^5=s+t) (a : CurveRing c) :
    wildShift c s hs (wildShift c t ht a)=wildShift c (s+t) hst a := by
  have comp (P : k[X]) : (P.comp (X+C t)).comp (X+C s)=P.comp (X+C (s+t)) := by
    rw [Polynomial.comp_assoc]
    congr 1
    simp [add_assoc]
  apply QuadraticAlgebra.ext
  · exact comp a.re
  · change (1 : k[X]) * ((1 : k[X]) * a.im.comp (X + C t)).comp (X + C s) =
      (1 : k[X]) * a.im.comp (X + C (s + t))
    simpa only [one_mul] using comp a.im

theorem wildShift_zero {k : Type*} [Field k] [CharP k 5] (c : k) (a : CurveRing c) :
    wildShift c 0 (by norm_num) a=a := by
  apply QuadraticAlgebra.ext <;> simp [wildShift,curveSubst,substPoly]

/-- TQT=Q on the entire coordinate ring, hence the tame inertia automorphism
reverses the wild translation, including its action on y. -/
theorem five_curve_reverse {k : Type*} [Field k] [CharP k 5]
    (c t r i : k) (ht : t^5=t) (hr : r^5-r= -2*c) (hi : i^2= -1)
    (f : CurveRing c) :
    wildShift c t ht (tameReflect c r i hr hi (wildShift c t ht f))=
      tameReflect c r i hr hi f := by
  have hcomp (P : k[X]) : ((P.comp (X+C t)).comp (C r-X)).comp (X+C t)=P.comp (C r-X) := by
    rw [Polynomial.comp_assoc,Polynomial.comp_assoc]
    congr 1
    simp
    <;> ring
  apply QuadraticAlgebra.ext <;> simp [wildShift,tameReflect,curveSubst,substPoly,Polynomial.mul_comp,hcomp]

/-- The same tame lift squares to the hyperelliptic involution, so is
bijective of order dividing four, independently of its action on classes. -/
theorem five_curve_tame_square {k : Type*} [Field k] [CharP k 5]
    (c r i : k) (hr : r^5-r= -2*c) (hi : i^2= -1) (f : CurveRing c) :
    tameReflect c r i hr hi (tameReflect c r i hr hi f) = ⟨f.re,-f.im⟩ := by
  have hcomp (P : k[X]) : (P.comp (C r-X)).comp (C r-X)=P := by
    rw [Polynomial.comp_assoc]
    simp
  apply QuadraticAlgebra.ext
  · exact hcomp f.re
  · change C i * (C i * f.im.comp (C r - X)).comp (C r - X) = -f.im
    rw [Polynomial.mul_comp, Polynomial.C_comp, hcomp]
    calc
      C i * (C i * f.im) = (C i) ^ 2 * f.im := by ring
      _ = -f.im := by
        rw [← map_pow, hi, map_neg, map_one]
        ring

theorem tameReflect_four {k : Type*} [Field k] [CharP k 5]
    (c r i : k) (hr : r^5-r= -2*c) (hi : i^2= -1) (f : CurveRing c) :
    let Q := tameReflect c r i hr hi
    Q (Q (Q (Q f)))=f := by
  dsimp only
  rw [five_curve_tame_square,five_curve_tame_square]
  apply QuadraticAlgebra.ext <;> simp

theorem tameReflect_injective {k : Type*} [Field k] [CharP k 5]
    (c r i : k) (hr : r^5-r= -2*c) (hi : i^2= -1) :
    Function.Injective (tameReflect c r i hr hi) := by
  intro a b h
  let Q := tameReflect c r i hr hi
  calc a = Q (Q (Q (Q a))) := (tameReflect_four c r i hr hi a).symm
       _ = Q (Q (Q (Q b))) := congrArg (fun v => Q (Q (Q v))) h
       _ = b := tameReflect_four c r i hr hi b

#print axioms curveSubst
#print axioms five_curve_reverse
#print axioms five_curve_tame_square
end
end BealCM.FiveFibre
