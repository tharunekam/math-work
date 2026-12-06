import DistinctDisplacements
import TranslationParameterBudget
import TemplatePlacement

namespace Erdos132.GenericRigidPlacement

open Finset Erdos132.TemplatePlacement Erdos132.GenericTranslation
open Erdos132.RegularRingCoordinates (chart)
open Erdos132.RationalRotation
open OMA.S_erdos_132 (rareDistances)
open scoped Classical

/-- Distinct complex displacements are exactly the distinct incoming planar
displacements required by the translation theorem. -/
theorem placed_displacements (A B : Finset ℂ) (u : ℂ)
    (inj : Set.InjOn (fun e : ℂ × ℂ => e.1-u*e.2) (↑(A ×ˢ B : Finset (ℂ × ℂ)) : Set (ℂ × ℂ))) :
    Set.InjOn (fun e : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) => e.2-e.1)
      (↑(place 0 1 A ×ˢ place 0 u B : Finset _) : Set _) := by
  intro e he f hf eq
  obtain ⟨x,y⟩ := e
  obtain ⟨v,w⟩ := f
  obtain ⟨xa,yb⟩ := mem_product.mp he
  obtain ⟨va,wb⟩ := mem_product.mp hf
  obtain ⟨a,ha,rfl⟩ := mem_image.mp xa
  obtain ⟨b,hb,rfl⟩ := mem_image.mp yb
  obtain ⟨c,hc,rfl⟩ := mem_image.mp va
  obtain ⟨d,hd,rfl⟩ := mem_image.mp wb
  change site 0 u b-site 0 1 a=site 0 u d-site 0 1 c at eq
  simp only [site,zero_add,one_mul] at eq
  have mapped : chart (u*b-a)=chart (u*d-c) := by simpa only [map_sub] using eq
  have backward : u*b-a=u*d-c := chart.injective mapped
  have forward : a-u*b=c-u*d := by linear_combination -backward
  have same : (a,b)=(c,d) := inj (mem_product.mpr ⟨ha,hb⟩) (mem_product.mpr ⟨hc,hd⟩) forward
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj same
  rfl

/-- The maximum possible product of distinct cross lengths occurs as rare
distances after every generic orientation and every generic parabolic translation. -/
theorem all_pairs (A B : Finset ℂ) {u : ℂ} (unit : ‖u‖=1)
    (orientation : u∉DistinctDisplacements.exceptional A B) {t : ℝ}
    (translation : t∉bad (place 0 1 A) (place 0 u B)) :
    A.card*B.card ≤ (rareDistances (place 0 1 A ∪ translated t (place 0 u B))).card := by
  have h := all_pairs_rare translation (placed_displacements A B u (DistinctDisplacements.injOn orientation))
  rwa [card_place 0 (by simp : ‖(1:ℂ)‖=1) A,card_place 0 unit B] at h

/-- Some natural parameter at most |F| lies outside any finite real exceptional set. -/
theorem small_integer_outside (F : Finset ℝ) : ∃ t : ℕ, t≤F.card ∧ (t:ℝ)∉F := by
  classical
  by_contra! covered
  have inside : ((range (F.card+1)).image (fun k : ℕ => (k:ℝ))) ⊆ F := by
    intro z member
    obtain ⟨k,small,rfl⟩ := mem_image.mp member
    exact covered k (Nat.le_of_lt_succ (mem_range.mp small))
  have bound := card_le_card inside
  have injective : Function.Injective (fun k : ℕ => (k:ℝ)) := by
    intro a b eq
    change (a : ℝ) = (b : ℝ) at eq
    exact Nat.cast_injective eq
  rw [card_image_of_injective _ injective,card_range] at bound
  omega

/-- Fully bounded deterministic search: the rotation uses (1+ik)/(1-ik)
and the translation uses (t,t²), each parameter a nonnegative integer. -/
theorem bounded_placement (A B : Finset ℂ) :
    ∃ k : ℕ, k≤(A ×ˢ B).offDiag.card ∧
      ∃ t : ℕ, t≤(bad (place 0 1 A) (place 0 (rationalPhase k) B)).card ∧
        A.card*B.card ≤ (rareDistances
          (place 0 1 A ∪ translated (t:ℝ) (place 0 (rationalPhase k) B))).card := by
  obtain ⟨k,limit,out⟩ := rational_phase_outside (DistinctDisplacements.exceptional A B)
  obtain ⟨t,size,good⟩ := small_integer_outside (bad (place 0 1 A) (place 0 (rationalPhase k) B))
  exact ⟨k,limit.trans (DistinctDisplacements.exceptional_card A B),t,size,
    all_pairs A B (rationalPhase_unit k) out good⟩

/-- An input-size bound for both searches, uniform over all coordinates of
A and B. The explicit polynomial is the translation budget of the placed pair. -/
theorem bounded_by_sizes (A B : Finset ℂ) :
    ∃ k : ℕ, k≤(A ×ˢ B).offDiag.card ∧ ∃ t : ℕ,
      t≤(A.card*B.card)*(2*(A.card*B.card-1)+4*(1+A.card*A.card+B.card*B.card)) ∧
      A.card*B.card ≤ (rareDistances
        (place 0 1 A ∪ translated (t:ℝ) (place 0 (rationalPhase k) B))).card := by
  obtain ⟨k,small,t,size,rare⟩ := bounded_placement A B
  have estimate := TranslationParameterBudget.bad_card_by_size
    (place 0 1 A) (place 0 (rationalPhase k) B)
  rw [card_place 0 (by simp : ‖(1:ℂ)‖=1) A,card_place 0 (rationalPhase_unit k) B] at estimate
  exact ⟨k,small,t,size.trans estimate,rare⟩

end Erdos132.GenericRigidPlacement

#print axioms Erdos132.GenericRigidPlacement.placed_displacements
#print axioms Erdos132.GenericRigidPlacement.all_pairs
#print axioms Erdos132.GenericRigidPlacement.small_integer_outside
#print axioms Erdos132.GenericRigidPlacement.bounded_placement
#print axioms Erdos132.GenericRigidPlacement.bounded_by_sizes
