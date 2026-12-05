import RotatingFamilyCoordinates
import GenericRotationSpectrum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Erdos132.RotationFrequencies

open Finset Erdos132.GenericRotationSpectrum (signature signatures)
open scoped Classical ComplexConjugate BigOperators

/-- The squared distances realized between bodies for the selected pairs
of indices when body i rotates by u^(2^i). -/
noncomputable def crossSquares (J : Finset (ℕ × ℕ)) (A : ℕ → Finset ℂ) (u : ℂ) : Finset ℝ :=
  J.biUnion (fun p => (A p.1 ×ˢ A p.2).image
    (fun edge => ‖u^(2^p.1)*edge.1-u^(2^p.2)*edge.2‖^2))

private noncomputable def tagged (A : ℕ → Finset ℂ) (p : ℕ × ℕ) : Finset Row :=
  (signatures (A p.1) (A p.2)).image (fun q => (gap p.1 p.2,q))

private theorem tagged_card (A : ℕ → Finset ℂ) (p : ℕ × ℕ) :
    (tagged A p).card=(signatures (A p.1) (A p.2)).card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

private theorem count_tags (J : Finset (ℕ × ℕ)) (A : ℕ → Finset ℂ) (ordered : ∀ p∈J,p.1<p.2) :
    (J.biUnion (tagged A)).card=∑ p ∈ J,(signatures (A p.1) (A p.2)).card := by
  have apart : (J : Set (ℕ × ℕ)).PairwiseDisjoint (tagged A) := by
    intro p hp q hq ne
    apply disjoint_left.mpr
    intro row rp rq
    obtain ⟨x,_,ex⟩ := mem_image.mp rp
    obtain ⟨y,_,ey⟩ := mem_image.mp rq
    have eq : gap p.1 p.2=gap q.1 q.2 := congrArg Prod.fst (ex.trans ey.symm)
    obtain ⟨a,b⟩ := gap_injective (ordered _ hp) (ordered _ hq) eq
    exact ne (Prod.ext a b)
  rw [card_biUnion apart]
  exact sum_congr rfl (fun p _ => tagged_card A p)

private theorem physical_values (J : Finset (ℕ × ℕ)) (A : ℕ → Finset ℂ)
    (ordered : ∀ p∈J,p.1<p.2) {u : ℂ} (unit : ‖u‖=1) :
    crossSquares J A u=(J.biUnion (tagged A)).image (rowValue u) := by
  ext d
  constructor
  · intro hd
    obtain ⟨p,pJ,inside⟩ := mem_biUnion.mp hd
    obtain ⟨⟨a,b⟩,edge,rfl⟩ := mem_image.mp inside
    have sig : signature (a,b)∈signatures (A p.1) (A p.2) := mem_image_of_mem _ edge
    have row : (gap p.1 p.2,signature (a,b))∈tagged A p := mem_image_of_mem _ sig
    exact mem_image.mpr ⟨_,mem_biUnion.mpr ⟨p,pJ,row⟩,(physical_row unit (ordered _ pJ) a b).symm⟩
  · intro hd
    obtain ⟨row,hr,rfl⟩ := mem_image.mp hd
    obtain ⟨p,pJ,inside⟩ := mem_biUnion.mp hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp inside
    obtain ⟨⟨a,b⟩,edge,rfl⟩ := mem_image.mp hs
    exact mem_biUnion.mpr ⟨p,pJ,mem_image.mpr ⟨(a,b),edge,physical_row unit (ordered _ pJ) a b⟩⟩

/-- Generic rotation at distinct dyadic speeds simultaneously realizes
every pairwise invariant and keeps the different body pairs disjoint. -/
theorem generic_cross_card (J : Finset (ℕ × ℕ)) (A : ℕ → Finset ℂ)
    (ordered : ∀ p∈J,p.1<p.2) (nonzero : ∀ i,∀ a∈A i,a≠0) :
    ∃ E : Finset ℂ, ∀ u : ℂ, ‖u‖=1 → u∉E →
      (crossSquares J A u).card=∑ p ∈ J,(signatures (A p.1) (A p.2)).card := by
  have valid (row : Row) (hr : row∈J.biUnion (tagged A)) : 0<row.1 ∧ row.2.2≠0 := by
    obtain ⟨p,pJ,inside⟩ := mem_biUnion.mp hr
    obtain ⟨s,hs,rfl⟩ := mem_image.mp inside
    obtain ⟨⟨a,b⟩,edge,rfl⟩ := mem_image.mp hs
    obtain ⟨ha,hb⟩ := mem_product.mp edge
    exact ⟨gap_pos (ordered _ pJ),mul_ne_zero (nonzero _ b hb) (by simpa using nonzero _ a ha)⟩
  obtain ⟨E,regular⟩ := exact_image_card (J.biUnion (tagged A)) valid
  refine ⟨E,?_⟩
  intro u unit out
  rw [physical_values J A ordered unit,regular u unit out,count_tags J A ordered]

end Erdos132.RotationFrequencies

#print axioms Erdos132.RotationFrequencies.generic_cross_card
