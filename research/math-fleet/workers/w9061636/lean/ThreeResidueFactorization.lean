import ThreeClusterTest
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot

open Polynomial

namespace BealCM

/-- The two characteristic-three residue centres solve this irreducible quadratic. -/
noncomputable def threeCentrePolynomial {k : Type*} [CommRing k] (e : k) : k[X] :=
  X^2+C e*X-1

theorem threeCentre_irreducible (e : ZMod 3) (he : e≠0) :
    Irreducible (threeCentrePolynomial e) := by
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · have hdeg : (threeCentrePolynomial e).natDegree=2 := by
      unfold threeCentrePolynomial
      compute_degree!
    rw [hdeg]
    decide
  · intro a h
    have no : ∀ e a : ZMod 3, e≠0 → a^2+e*a-1≠0 := by decide
    apply no e a he
    simpa [Polynomial.IsRoot,threeCentrePolynomial] using h

/-- For every lift of X mod 3 with X²=1, the reduced sextic is the cube
of its quadratic residue polynomial. No condition on Y is needed here. -/
theorem frey_three_cube {k : Type*} [CommRing k] [CharP k 3]
    (e y u : k) (he : e^2=1) :
    freyAtThree e y u=(u^2+e*u-1)^3 := by
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  have h₁₀ : (10:k)=1 := by linear_combination 3*h₃
  have h₁₂ : (12:k)=0 := by linear_combination 4*h₃
  have h₅ : (5:k)=-1 := by linear_combination 2*h₃
  have he₃ : e^3=e := by linear_combination e*he
  rw [sub_pow_char,add_pow_char,mul_pow,he₃]
  unfold freyAtThree
  rw [h₁₀,h₁₂,h₅,he]
  ring

/-- Over the quadratic residue extension these are exactly the two linear
factors. They each appear with multiplicity three. -/
theorem frey_three_factored {k : Type*} [CommRing k] [CharP k 3]
    (e w y u : k) (he : e^2=1) (hw : w^2+w=1) :
    freyAtThree e y u=(u-e*w)^3*(u-(-e*(1+w)))^3 := by
  rw [frey_three_cube _ _ _ he,← mul_pow]
  congr 1
  calc
    u^2+e*u-1 = u^2+e*u-e^2*(w^2+w) := by rw [he,hw]; ring
    _ = (u-e*w)*(u-(-e*(1+w))) := by ring

/-- The two cubic clusters are exchanged by residue Frobenius. Their
separation has nonzero square five, which remains nonzero in characteristic three. -/
theorem frey_three_centres_frobenius {k : Type*} [Field k] [CharP k 3]
    (e w : k) (he : e^2=1) (hw : w^2+w=1) :
    e*w≠-e*(1+w) ∧ (e*w)^3=-e*(1+w) ∧ (-e*(1+w))^3=e*w := by
  have h₃ : (3:k)=0 := CharP.cast_eq_zero k 3
  have h₅ : (5:k)=-1 := by linear_combination 2*h₃
  have he₃ : e^3=e := by linear_combination e*he
  have hw₃ : w^3=-(1+w) := by linear_combination (w-1)*hw+w*h₃
  have hsep : (e*w-(-e*(1+w)))^2=5 := by
    calc
      _ = e^2*(1+4*(w^2+w)) := by ring
      _ = 5 := by rw [he,hw]; ring
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [h,sub_self,zero_pow (by decide),h₅] at hsep
    exact (neg_ne_zero.mpr one_ne_zero) hsep.symm
  · rw [mul_pow,he₃,hw₃]
    ring
  · rw [mul_pow,add_pow_char,hw₃]
    have h : (-e)^3=-e := by linear_combination -he₃
    rw [h]
    ring

/-- A multiset equality counts the two residue classes, including multiplicity,
over any splitting residue field. -/
theorem frey_three_residue_roots {k : Type*} [Field k] [CharP k 3]
    (e w y : k) (he : e^2=1) (hw : w^2+w=1) :
    (freyAtThree (C e) (C y) X).roots =
      3 • ({e*w} : Multiset k) + 3 • ({-e*(1+w)} : Multiset k) := by
  classical
  have he' : (C e)^2=1 := by simpa using congrArg (C : k →+* k[X]) he
  have hw' : (C w)^2+C w=1 := by simpa using congrArg (C : k →+* k[X]) hw
  have hf : freyAtThree (C e) (C y) X =
      (X-C (e*w))^3*(X-C (-e*(1+w)))^3 := by
    simpa using frey_three_factored (C e) (C w) (C y) X he' hw'
  rw [hf,Polynomial.roots_mul (mul_ne_zero (pow_ne_zero _ (X_sub_C_ne_zero _))
    (pow_ne_zero _ (X_sub_C_ne_zero _)))]
  simp [Polynomial.roots_pow]

/-- The canonical quadratic adjoining ring is a concrete splitting residue
field. Its generator satisfies the exact relation used in the centre routines. -/
theorem three_canonical_centre :
    let f := threeCentrePolynomial (1:ZMod 3)
    let w := AdjoinRoot.root f
    w^2+w=1 := by
  dsimp only
  have h := AdjoinRoot.eval₂_root (threeCentrePolynomial (1:ZMod 3))
  simpa [threeCentrePolynomial,sub_eq_zero] using h

#print axioms threeCentre_irreducible
#print axioms frey_three_cube
#print axioms frey_three_centres_frobenius
#print axioms frey_three_residue_roots
#print axioms three_canonical_centre
end BealCM
