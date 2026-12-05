import ConjugateResidues
import Mathlib.Data.Complex.Basic

namespace Erdos132.ConjugateResidues

open Erdos132.PlanarGram
open OMA.S_erdos_132 (rareDistances)
open scoped ComplexConjugate

/-- A real-plane realization of the conjugate norm model. The origin may
be translated, and a common nonzero scale is allowed. -/
theorem complex_coordinates {R F : Type*} [CommRing R] [IsDomain R]
    [Field F] [CharP F 2] [LinearOrder F]
    (A : Finset Plane) (rho : R →+* F) (onto : Function.Surjective rho)
    (pi unit : R) (pn : pi ≠ 0) (pz : rho pi = 0) (un : rho unit ≠ 0)
    (kernel_pi : ∀ a, rho a = 0 → ∃ c, a=pi*c)
    (separated : ∀ a : R, (∀ k : Nat, pi^k ∣ a) → a=0)
    (sigma : R →+* R) (uniformizer : sigma pi = pi*unit) (acts : ∀ a, rho (sigma a)=rho a)
    (embed : R →+* ℂ) (faithful : Function.Injective embed)
    (conjugates : ∀ a, embed (sigma a) = conj (embed a))
    (z : Plane → R) (origin : ℂ) (scale : ℝ) (nonzero : scale ≠ 0)
    (coords : ∀ x ∈ A, (embed (z x)).re = origin.re+scale*x 0 ∧
      (embed (z x)).im = origin.im+scale*x 1) : A.card ≤ 2^(rareDistances A).card := by
  classical
  have metric (x : Plane) (hx : x ∈ A) (y : Plane) (hy : y ∈ A) :
      embed ((z y-z x)*sigma (z y-z x)) = ((scale^2*(dist x y)^2 : ℝ) : ℂ) := by
    rw [map_mul,conjugates,map_sub,Complex.mul_conj]
    apply congrArg Complex.ofReal
    change Complex.normSq (embed (z y)-embed (z x)) = scale^2*sqDist x y
    rw [Complex.normSq_apply,sqDist_coords]
    simp only [Complex.sub_re, Complex.sub_im,(coords y hy).1,(coords y hy).2,
      (coords x hx).1,(coords x hx).2]
    ring
  let score (d : ℝ) := if h : ∃ q : R, embed q = ((scale^2*d^2 : ℝ) : ℂ) then h.choose else 0
  refine card_le A rho onto pi unit pn pz un kernel_pi separated sigma uniformizer acts z ?_ score ?_
  · intro x hx y hy eq
    have h := metric x hx y hy
    rw [eq,sub_self,zero_mul,map_zero] at h
    have hr := Complex.ofReal_eq_zero.mp h.symm
    apply dist_eq_zero.mp
    exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ nonzero))
  · intro x hx y hy
    have h : ∃ q : R, embed q = ((scale^2*(dist x y)^2 : ℝ) : ℂ) := ⟨_,metric x hx y hy⟩
    apply faithful
    simpa only [score,dif_pos h,h.choose_spec] using (metric x hx y hy).symm

end Erdos132.ConjugateResidues

#print axioms Erdos132.ConjugateResidues.complex_coordinates
