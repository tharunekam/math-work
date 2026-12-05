import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.RationalRotation

open Finset
open scoped Classical ComplexConjugate

private noncomputable def numerator (k : ℕ) : ℂ := ⟨1,k⟩

/-- The k-th rational unit phase (1+ik)/(1-ik). -/
noncomputable def rationalPhase (k : ℕ) : ℂ := numerator k/conj (numerator k)

private theorem numerator_ne (k : ℕ) : numerator k ≠ 0 := by
  intro eq
  have r := congrArg Complex.re eq
  exact one_ne_zero (show (1:ℝ)=0 from r)

private theorem denominator_ne (k : ℕ) : conj (numerator k) ≠ 0 := by
  intro eq
  have r := congrArg Complex.re eq
  exact one_ne_zero (show (1:ℝ)=0 from r)

theorem rationalPhase_unit (k : ℕ) : ‖rationalPhase k‖=1 := by
  have same : ‖conj (numerator k)‖=‖numerator k‖ := by simp
  rw [rationalPhase,norm_div,same,div_self (norm_ne_zero_iff.mpr (numerator_ne k))]

theorem rationalPhase_injective : Function.Injective rationalPhase := by
  intro i j eq
  have cross := (div_eq_div_iff (denominator_ne i) (denominator_ne j)).mp eq
  have imag := congrArg Complex.im cross
  change (1:ℝ)*(-(j:ℝ))+(i:ℝ)*1=1*(-(i:ℝ))+(j:ℝ)*1 at imag
  have equal : (i:ℝ)=(j:ℝ) := by linarith only [imag]
  exact_mod_cast equal

/-- E.card+1 deterministic rational phases suffice to avoid any finite exceptional
set; the conclusion includes the finite search bound on the integer parameter. -/
theorem rational_phase_outside (E : Finset ℂ) :
    ∃ k : ℕ, k≤E.card ∧ rationalPhase k∉E := by
  classical
  by_contra! covered
  have inside : ((range (E.card+1)).image rationalPhase) ⊆ E := by
    intro z member
    obtain ⟨k,small,rfl⟩ := mem_image.mp member
    exact covered k (Nat.le_of_lt_succ (mem_range.mp small))
  have bound := card_le_card inside
  rw [card_image_of_injective _ rationalPhase_injective,card_range] at bound
  omega

end Erdos132.RationalRotation

#print axioms Erdos132.RationalRotation.rationalPhase_unit
#print axioms Erdos132.RationalRotation.rationalPhase_injective
#print axioms Erdos132.RationalRotation.rational_phase_outside
