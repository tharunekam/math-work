import GenericRotationSpectrum
import RotationRationalParameters

namespace Erdos132.GenericRotationSpectrum

open Finset Erdos132.RationalRotation
open scoped Classical ComplexConjugate

theorem real_of_mem_phases {u z : ℂ} {t : ℝ} (unit : ‖u‖=1) (member : u∈phases z t) :
    (u*z).re=t := by
  by_cases zero : z=0
  · have uz : u=0 := by simpa [phases,zero] using member
    simp [uz] at unit
  · rcases mem_insert.mp member with first | second
    · exact congrArg Complex.re ((eq_div_iff zero).mp first)
    · exact congrArg Complex.re ((eq_div_iff zero).mp (mem_singleton.mp second))

/-- On the unit circle the explicit exceptional set is exact: every listed
unit phase identifies two distinct signatures. -/
theorem exceptional_iff {u : ℂ} (unit : ‖u‖=1) (D : Finset (ℝ × ℂ)) :
    u∈exceptional D ↔ ¬Set.InjOn (value u) D := by
  constructor
  · intro h inj
    obtain ⟨⟨s,t⟩,pair,member⟩ := mem_biUnion.mp h
    obtain ⟨hs,ht,ne⟩ := mem_offDiag.mp pair
    apply ne
    apply inj hs ht
    change u∈phases (s.2-t.2) ((s.1-t.1)/2) at member
    have take := real_of_mem_phases unit member
    rw [mul_sub,Complex.sub_re] at take
    unfold value
    linarith only [take]
  · intro neg
    by_contra out
    exact neg (value_injective unit out)

theorem card_le_signatures (A B : Finset ℂ) {u : ℂ} (unit : ‖u‖=1) :
    (cross A B u).card≤(signatures A B).card := by
  rw [card_value_image A B unit]
  exact card_image_le

theorem cardinal_drop_iff (A B : Finset ℂ) {u : ℂ} (unit : ‖u‖=1) :
    (cross A B u).card < (signatures A B).card ↔ u∈exceptional (signatures A B) := by
  rw [exceptional_iff unit]
  have eq : (cross A B u).card=(signatures A B).card ↔
      Set.InjOn (value u) (signatures A B) := by
    rw [card_value_image A B unit]
    exact card_image_iff
  have le := card_le_signatures A B unit
  constructor
  · intro less inj
    exact (Nat.ne_of_lt less) (eq.mpr inj)
  · intro neg
    have ne : (cross A B u).card ≠ (signatures A B).card := fun equal => neg (eq.mp equal)
    omega

theorem maximum_at_rational_phase (A B : Finset ℂ) :
    ∃ k : ℕ, k≤(signatures A B).offDiag.card*2 ∧
      (cross A B (rationalPhase k)).card=(signatures A B).card := by
  obtain ⟨k,small,good⟩ := rational_phase_outside (exceptional (signatures A B))
  exact ⟨k,small.trans (exceptional_card _),exact_card A B (rationalPhase_unit k) good⟩

end Erdos132.GenericRotationSpectrum

#print axioms Erdos132.GenericRotationSpectrum.cardinal_drop_iff
#print axioms Erdos132.GenericRotationSpectrum.maximum_at_rational_phase
