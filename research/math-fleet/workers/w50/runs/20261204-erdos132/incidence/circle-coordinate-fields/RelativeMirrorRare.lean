import RelativeMirrorBudget
import ConstructibleRare

namespace Erdos132.RelativeMirrorBudget
open Finset CircleFieldTower ArbitraryFieldRows
open OMA.S_erdos_132 (rareDistances)
open scoped ComplexConjugate Classical

theorem spectrum_inclusion {S A : Finset ℂ} (h : S ⊆ A) : spectrum S ⊆ spectrum A := by
  classical
  intro d hd
  obtain ⟨⟨x,y⟩, hm, rfl⟩ := mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := mem_offDiag.mp hm
  exact mem_image.mpr ⟨(x,y),mem_offDiag.mpr ⟨h hx,h hy,ne⟩,rfl⟩

/-- Actual canonical rare-distance count for an arbitrary field tower
inside a larger finite configuration, sharp with respect to the base
reflection loss in the preceding distance budget. -/
theorem canonical (A : Finset ℂ) (s M : ℕ) (U : ℕ → Finset ℂ)
    (K : ℕ → IntermediateField ℚ ℂ) (p : ℕ → ℂ)
    (sub : U s ⊆ A) (size : 2 ≤ A.card) (one : 1 ≤ M) (two : 2 ≤ (U 0).card)
    (base : ∀ a b, Function.Involutive (ReflectionPersistence.anti a b) →
      (ReflectionPersistence.moved (U 0) (ReflectionPersistence.anti a b)).card ≤ 2*M)
    (step : ∀ j < s, U (j+1) = insert (p j) (U j))
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    let b := ∑ j ∈ range s, debit (K j) (U j) (p j)
    2*((spectrum (U 0)).card + s*(U 0).card + triangular s) + 2 ≤
      2*(rareDistances (ConstructibleRare.planar A)).card + A.card + 2*(b*M) := by
  classical
  have budget := weighted s M U K p one two base step no bk ck
  have actual := card_le_card (spectrum_inclusion sub)
  have raw := ConstructibleRare.from_budget A A 0 size (by simp)
  simp only [zero_pow (by decide : 2≠0),mul_zero,zero_add,add_zero] at raw
  dsimp only
  omega

end Erdos132.RelativeMirrorBudget
#print axioms Erdos132.RelativeMirrorBudget.spectrum_inclusion
#print axioms Erdos132.RelativeMirrorBudget.canonical
