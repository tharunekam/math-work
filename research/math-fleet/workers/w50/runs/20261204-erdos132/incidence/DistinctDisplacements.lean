import RotationRationalParameters
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace Erdos132.DistinctDisplacements

open Finset
open scoped Classical

/-- A collision e.1-u*e.2=f.1-u*f.2 determines u uniquely whenever
the moving endpoints differ. With equal moving endpoints this expression is
zero, which cannot remove any unit phase. -/
noncomputable def orientation (q : (ℂ × ℂ) × (ℂ × ℂ)) : ℂ :=
  (q.1.1-q.2.1)/(q.1.2-q.2.2)

noncomputable def exceptional (A B : Finset ℂ) : Finset ℂ :=
  (A ×ˢ B).offDiag.image orientation

theorem exceptional_card (A B : Finset ℂ) :
    (exceptional A B).card ≤ (A ×ˢ B).offDiag.card := card_image_le

theorem injOn {A B : Finset ℂ} {u : ℂ} (outside : u∉exceptional A B) :
    Set.InjOn (fun e : ℂ × ℂ => e.1-u*e.2) (↑(A ×ˢ B : Finset (ℂ × ℂ)) : Set (ℂ × ℂ)) := by
  intro e he f hf eq
  change e.1-u*e.2=f.1-u*f.2 at eq
  by_cases h : e.2=f.2
  · apply Prod.ext ?_ h
    rw [h] at eq
    linear_combination eq
  · by_contra distinct
    apply outside
    apply mem_image.mpr
    refine ⟨(e,f),mem_offDiag.mpr ⟨he,hf,distinct⟩,?_⟩
    change (e.1-f.1)/(e.2-f.2)=u
    apply Eq.symm
    apply (eq_div_iff (sub_ne_zero.mpr h)).mpr
    linear_combination -eq

/-- At a nonzero orientation, the explicit list records exactly the possible
collisions, even when the original templates contain the rotation center. -/
theorem exceptional_iff {A B : Finset ℂ} {u : ℂ} (nonzero : u≠0) :
    u∈exceptional A B ↔ ¬Set.InjOn (fun e : ℂ × ℂ => e.1-u*e.2) (↑(A ×ˢ B : Finset (ℂ × ℂ)) : Set (ℂ × ℂ)) := by
  constructor
  · intro member injective
    obtain ⟨⟨e,f⟩,off,phase⟩ := mem_image.mp member
    obtain ⟨he,hf,distinct⟩ := mem_offDiag.mp off
    change (e.1-f.1)/(e.2-f.2)=u at phase
    have diff : e.2-f.2≠0 := by
      intro zero
      rw [zero,div_zero] at phase
      exact nonzero phase.symm
    have prod := (eq_div_iff diff).mp phase.symm
    apply distinct
    apply injective he hf
    change e.1-u*e.2=f.1-u*f.2
    linear_combination -prod
  · intro failed
    by_contra outside
    exact failed (injOn outside)

theorem card_image (A B : Finset ℂ) {u : ℂ} (outside : u∉exceptional A B) :
    ((A ×ˢ B).image (fun e : ℂ × ℂ => e.1-u*e.2)).card = A.card*B.card := by
  rw [card_image_of_injOn (injOn outside),card_product]

/-- Among the first N(N-1)+1 rational phases, where N=|A||B|, some
orientation has no two equal cross displacements. -/
theorem rational_orientation (A B : Finset ℂ) :
    ∃ k : ℕ, k≤(A ×ˢ B).offDiag.card ∧
      Set.InjOn (fun e : ℂ × ℂ => e.1-RationalRotation.rationalPhase k*e.2) (↑(A ×ˢ B : Finset (ℂ × ℂ)) : Set (ℂ × ℂ)) := by
  obtain ⟨k,small,good⟩ := RationalRotation.rational_phase_outside (exceptional A B)
  exact ⟨k,small.trans (exceptional_card A B),injOn good⟩

end Erdos132.DistinctDisplacements

#print axioms Erdos132.DistinctDisplacements.exceptional_card
#print axioms Erdos132.DistinctDisplacements.injOn
#print axioms Erdos132.DistinctDisplacements.exceptional_iff
#print axioms Erdos132.DistinctDisplacements.card_image
#print axioms Erdos132.DistinctDisplacements.rational_orientation
