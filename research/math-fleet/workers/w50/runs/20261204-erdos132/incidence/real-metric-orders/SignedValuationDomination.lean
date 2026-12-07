import SignedKrullLevel
import Mathlib.RingTheory.Valuation.LocalSubring

/-! Passing from a sign specialization of the actual rotation subring to a
valuation on the ambient coordinate field. The proper-ideal form of the
local domination theorem suffices. -/

namespace Erdos132.SignedValuationDomination
open Erdos132.SignedKrullLevel

variable {K F : Type*} [Field K] [Field F]

/-- The inclusion into the resulting valuation ring preserves the element of
the original ambient field and sends every element of the chosen proper
ideal to residue zero. -/
theorem lift_ideal (A : Subring K) (J : Ideal A) (proper : J≠⊤) :
    ∃ (V : ValuationSubring K) (f : A →+* V.valuation.valuationSubring),
      (∀ a : A,(f a:K)=(a:K)) ∧
        (∀ a∈J,red V.valuation (f a)=0) := by
  obtain ⟨V,sub,small⟩ := Ideal.image_subset_nonunits_valuationSubring J proper
  let f : A →+* V.valuation.valuationSubring :=
    A.subtype.codRestrict V.valuation.valuationSubring.toSubring (fun a =>
      (V.valuation.mem_valuationSubring_iff _).mpr ((V.valuation_le_one_iff _).mpr (sub a.property)))
  refine ⟨V,f,fun _ => rfl,?_⟩
  intro a ha
  have inside : (a:K)∈V.nonunits := small ⟨a,ha,rfl⟩
  apply (IsLocalRing.residue_eq_zero_iff _).mpr
  apply V.valuation.mem_maximalIdeal_iff.mpr
  exact V.mem_nonunits_iff.mp inside

/-- A sign-valued field specialization of actual displacement quotients
supplies the signed Krull valuation used in the finite-grade theorems. -/
theorem from_specialization (A : Subring K) (φ : A →+* F) :
    ∃ V : ValuationSubring K, ∀ (u w : K),
      (∃ a : A, (a:K)*w=u ∧ (φ a=1 ∨ φ a= -1)) → SignedRatio V.valuation u w := by
  have proper : RingHom.ker φ≠⊤ := by
    intro e
    have h : (1:A)∈RingHom.ker φ := by rw [e]; exact Submodule.mem_top
    have z : φ 1=0 := h
    simpa using z
  obtain ⟨V,f,inc,kill⟩ := lift_ideal A (RingHom.ker φ) proper
  refine ⟨V,?_⟩
  intro u w evidence
  obtain ⟨a,link,sign⟩ := evidence
  refine ⟨f a,by simpa only [inc] using link,?_⟩
  rcases sign with pos|neg
  · left
    have h : a-1∈RingHom.ker φ := by change φ (a-1)=0; rw [map_sub,pos,map_one,sub_self]
    have z := kill (a-1) h
    simpa only [map_sub,map_one,sub_eq_zero] using z
  · right
    have h : a+1∈RingHom.ker φ := by change φ (a+1)=0; rw [map_add,neg,map_one,neg_add_cancel]
    have z := kill (a+1) h
    simpa only [map_add,map_one,add_eq_zero_iff_eq_neg] using z

/-- Equivalently, divisibility of all the rotation equations by a proper
ideal of the *actual* subring directly supplies such a valuation. -/
theorem from_rotation_equations (A : Subring K) (J : Ideal A) (proper : J≠⊤) :
    ∃ V : ValuationSubring K, ∀ u w : K,
      (∃ a : A,(a:K)*w=u ∧ a^2-1∈J) → SignedRatio V.valuation u w := by
  obtain ⟨V,f,inc,kill⟩ := lift_ideal A J proper
  refine ⟨V,?_⟩
  intro u w evidence
  obtain ⟨a,link,quad⟩ := evidence
  refine ⟨f a,by simpa only [inc] using link,?_⟩
  have z := kill _ quad
  simp only [map_sub,map_pow,map_one,sub_eq_zero] at z
  have fact : ((red V.valuation (f a))-1)*((red V.valuation (f a))+1)=0 := by
    linear_combination z
  rcases mul_eq_zero.mp fact with p|m
  · exact .inl (sub_eq_zero.mp p)
  · right
    linear_combination m

/-- The usual rotation relations a-a⁻¹ generate the same needed quadratic
equations for the present implication. -/
theorem square_of_inverse_relation {A : Type*} [CommRing A] (J : Ideal A) (a : Aˣ)
    (h : (a:A)-((a⁻¹:Aˣ):A)∈J) : (a:A)^2-1∈J := by
  have m := J.mul_mem_left (a:A) h
  simpa only [mul_sub,←pow_two,Units.mul_inv] using m

end Erdos132.SignedValuationDomination

#print axioms Erdos132.SignedValuationDomination.lift_ideal
#print axioms Erdos132.SignedValuationDomination.from_specialization
#print axioms Erdos132.SignedValuationDomination.from_rotation_equations
