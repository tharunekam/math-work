import MixedCyclicPolynomialPhase
import RegisteredDerivativeFamilies

namespace E138Regularity.Higher
open Finset OMA.AP4Counting
open scoped BigOperators ComplexConjugate

/-- The complex multiplicative cube with conjugation on the lower
face; for a real input this is the registered Boolean-cube product. -/
noncomputable def complexMixedDerivative {G : Type*} [AddCommMonoid G] :
    List G → (G → ℂ) → G → ℂ
  | [], f, x => f x
  | a::hs, f, x => complexMixedDerivative hs f (x+a)*conj (complexMixedDerivative hs f x)

theorem complex_mixed_real {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℝ)
    (w : Fin n → ZMod p) (x : ZMod p) :
    complexMixedDerivative (List.ofFn w) (fun y => (f y:ℂ)) x=(multiDerivative f w x:ℂ) := by
  classical
  induction n generalizing x with
  | zero => simp [multiDerivative,complexMixedDerivative]
  | succ m ih =>
    have l : List.ofFn w=w 0::List.ofFn (Fin.tail w) := List.ofFn_succ (f:=w)
    have e : multiDerivative f w x=derivative (multiDerivative f (Fin.tail w)) (w 0) x := by
      rw [← multiDerivative_cons_eq,Fin.cons_self_tail]
    rw [l,complexMixedDerivative,e]
    simp only [ih,Complex.conj_ofReal,derivative,Complex.ofReal_mul]
    exact mul_comm _ _

/-- Twisting any function by the conjugated character of a polynomial
twists each cube by the conjugated character of its additive difference. -/
theorem complex_mixed_twist {p : ℕ} [NeZero p] (hs : List (ZMod p)) (f : ZMod p → ℂ)
    (P : ZMod p → ZMod p) (χ : AddChar (ZMod p) ℂ) (x : ZMod p) :
    complexMixedDerivative hs (fun y => f y*conj (χ (P y))) x =
      complexMixedDerivative hs f x*conj (χ (mixedPhaseDifference hs P x)) := by
  induction hs generalizing x with
  | nil => rfl
  | cons a t ih =>
    simp only [complexMixedDerivative,mixedPhaseDifference,ih,sub_eq_add_neg,
      AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj,map_mul,Complex.conj_conj]
    ring

/-- The normalized degree-(m+1) monomial cancels a coefficient times
the product of all m shifts from every heavy Fourier frequency, with
no loss. The result holds at every residual frequency, including zero. -/
theorem polynomial_twist_fourier_norm {p : ℕ} [Fact p.Prime] (hs : List (ZMod p))
    (valid : ((hs.length+1).factorial:ZMod p)≠0) (a ν : ZMod p) (f : ZMod p → ℂ) :
    let P := fun y : ZMod p => (a/((hs.length+1).factorial:ZMod p))*y^(hs.length+1)
    let F := fun y => f y*conj (ZMod.stdAddChar (P y))
    ‖fourierCoeff (complexMixedDerivative hs F) (AddChar.zmodAddEquiv ν)‖ =
      ‖fourierCoeff (complexMixedDerivative hs f) (AddChar.zmodAddEquiv (ν+a*hs.prod))‖ := by
  classical
  intro P F
  let c := conj (ZMod.stdAddChar (mixedPhaseDifference hs P 0))
  have point (x : ZMod p) :
      conj (AddChar.zmodAddEquiv ν x) * complexMixedDerivative hs F x =
      c*(conj (AddChar.zmodAddEquiv (ν+a*hs.prod) x)*complexMixedDerivative hs f x) := by
    change conj (AddChar.zmodAddEquiv ν x)*complexMixedDerivative hs
      (fun y => f y*conj (ZMod.stdAddChar (P y))) x=_
    rw [complex_mixed_twist]
    have phase : mixedPhaseDifference hs P x=mixedPhaseDifference hs P 0+a*hs.prod*x :=
      normalized_cyclic_phase hs valid a x
    simp only [c,phase,zmod_character_eq_standard,add_mul,AddChar.map_add_eq_mul,map_mul]
    ring
  have integral : fourierCoeff (complexMixedDerivative hs F) (AddChar.zmodAddEquiv ν) =
      c*fourierCoeff (complexMixedDerivative hs f) (AddChar.zmodAddEquiv (ν+a*hs.prod)) := by
    unfold fourierCoeff
    rw [Finset.mul_expect]
    exact Finset.expect_congr rfl (fun x _ => point x)
  rw [integral,norm_mul]
  simp [c,Complex.norm_conj,AddChar.norm_apply]

/-- The registered real derivative, including support zeros, transfers
its exact Fourier energy to the twisted complex signal at the residual
frequency. The single polynomial is common to every tuple of length n. -/
theorem registered_derivative_twist_energy {p n : ℕ} [Fact p.Prime] (w : Fin n → ZMod p)
    (valid : ((n+1).factorial:ZMod p)≠0) (a ξ : ZMod p) (f : ZMod p → ℝ) :
    let hs := List.ofFn w
    let P := fun y : ZMod p => (a/((n+1).factorial:ZMod p))*y^(n+1)
    let F := fun y => (f y:ℂ)*conj (ZMod.stdAddChar (P y))
    Complex.normSq (fourierCoeff (complexMixedDerivative hs F) (AddChar.zmodAddEquiv (ξ-a*hs.prod))) =
      Complex.normSq (fourierCoeff (fun x => (multiDerivative f w x:ℂ)) (AddChar.zmodAddEquiv ξ)) := by
  classical
  intro hs P F
  have len : hs.length=n := List.length_ofFn
  have ok : ((hs.length+1).factorial:ZMod p)≠0 := by rwa [len]
  have h := polynomial_twist_fourier_norm hs ok a (ξ-a*hs.prod) (fun y => (f y:ℂ))
  have realCube : complexMixedDerivative hs (fun y => (f y:ℂ)) = fun x => (multiDerivative f w x:ℂ) :=
    funext (complex_mixed_real f w)
  rw [realCube,sub_add_cancel,len] at h
  simp only [Complex.normSq_eq_norm_sq]
  exact congrArg (fun z:ℝ => z^2) h

end E138Regularity.Higher
