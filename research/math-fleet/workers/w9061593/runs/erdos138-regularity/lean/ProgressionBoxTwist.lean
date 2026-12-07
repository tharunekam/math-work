import AffineBoxFrequencyFaces
import CyclicPolynomialTwist

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate

private theorem tuple_list_product {R : Type*} [CommMonoid R] {m : ℕ} (w : Fin m → R) :
    (List.ofFn w).prod=∏ i, w i := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,List.prod_cons,Fin.prod_univ_succ]
    exact congrArg (fun a => w 0*a) (ih (Fin.tail w))

/-- One fixed degree-(m+1) polynomial removes the top term throughout
a cyclic progression box. The Fourier energy is identical pointwise at
each shift tuple; the residual frequency is a sum of proper faces.
There is no restriction on how the qualifying shift tuples are chosen. -/
theorem progression_box_twist_energy {p m : ℕ} [Fact p.Prime]
    (P : AxisPolynomial (ZMod p) m) (q : ZMod p) (hq : q≠0) (start : Fin m → ZMod p)
    (valid : ((m+1).factorial:ZMod p)≠0) (f : ZMod p → ℝ) :
    let a := q⁻¹^m*axisPolynomialTop m P
    let Q := fun x:ZMod p => (a/((m+1).factorial:ZMod p))*x^(m+1)
    let F := fun x => (f x:ℂ)*conj (ZMod.stdAddChar (Q x))
    ∃ face : Fin m → (Fin m → ZMod p) → ZMod p, ∀ j : Fin m → ZMod p,
      let w := fun i => start i+q*j i
      Complex.normSq (fourierCoeff (complexMixedDerivative (List.ofFn w) F)
        (AddChar.zmodAddEquiv (∑ i, face i (Function.update w i 0)))) =
      Complex.normSq (fourierCoeff (fun x => (multiDerivative f w x:ℂ))
        (AddChar.zmodAddEquiv (axisPolynomialValue m P j))) := by
  classical
  intro a Q F
  obtain ⟨face,law⟩ := progression_box_frequency_faces P q hq start
  refine ⟨face,?_⟩
  intro j w
  have decomposition : axisPolynomialValue m P j=a*(∏ i,w i)+∑ i, face i (Function.update w i 0) := law j
  have rest : axisPolynomialValue m P j-a*(List.ofFn w).prod=∑ i, face i (Function.update w i 0) := by
    rw [tuple_list_product,decomposition]
    abel
  have transfer := registered_derivative_twist_energy w valid a (axisPolynomialValue m P j) f
  change Complex.normSq (fourierCoeff (complexMixedDerivative (List.ofFn w) F)
        (AddChar.zmodAddEquiv (axisPolynomialValue m P j-a*(List.ofFn w).prod))) = _ at transfer
  rwa [rest] at transfer

end E138Regularity.Higher
