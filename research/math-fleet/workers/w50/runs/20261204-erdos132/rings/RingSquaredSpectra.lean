import TwoRingGeometry

namespace Erdos132.RingSquaredSpectra

open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum crossSpectrum)
open scoped Classical

noncomputable def squares (A : Finset ℝ) : Finset ℝ := A.image (fun d => d^2)

private theorem sq_injective {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a^2 = b^2) : a = b := by
  have fac : (a-b)*(a+b)=0 := by nlinarith only [h]
  rcases mul_eq_zero.mp fac with same|zero <;> linarith

theorem spectrum_nonneg (A : Finset Plane) (d : ℝ) (h : d ∈ spectrum A) : 0 ≤ d := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact dist_nonneg

theorem cross_nonneg (A B : Finset Plane) (d : ℝ) (h : d ∈ crossSpectrum A B) : 0 ≤ d := by
  obtain ⟨p,_,rfl⟩ := mem_image.mp h
  exact dist_nonneg

theorem card_squares (A : Finset ℝ) (pos : ∀ d ∈ A, 0 ≤ d) : (squares A).card = A.card := by
  classical
  symm
  apply card_bij (fun a _ => a^2)
  · intro a h
    exact mem_image.mpr ⟨a,h,rfl⟩
  · intro a h b k eq
    exact sq_injective (pos a h) (pos b k) eq
  · intro z hz
    obtain ⟨a,ha,eq⟩ := mem_image.mp hz
    exact ⟨a,ha,eq⟩

theorem squares_difference (A B : Finset ℝ) (pa : ∀ d ∈ A, 0 ≤ d) (pb : ∀ d ∈ B, 0 ≤ d) :
    squares (A \ B) = squares A \ squares B := by
  classical
  ext z
  constructor
  · intro h
    obtain ⟨a,own,rfl⟩ := mem_image.mp h
    obtain ⟨aa,out⟩ := mem_sdiff.mp own
    refine mem_sdiff.mpr ⟨mem_image.mpr ⟨a,aa,rfl⟩,?_⟩
    intro other
    obtain ⟨b,bb,eq⟩ := mem_image.mp other
    have same : b=a := sq_injective (pb b bb) (pa a aa) eq
    exact out (same ▸ bb)
  · intro h
    obtain ⟨left,away⟩ := mem_sdiff.mp h
    obtain ⟨a,aa,rfl⟩ := mem_image.mp left
    exact mem_image.mpr ⟨a,mem_sdiff.mpr ⟨aa,fun bb => away (mem_image.mpr ⟨a,bb,rfl⟩)⟩,rfl⟩

theorem difference_card (A B : Finset ℝ) (pa : ∀ d ∈ A, 0 ≤ d) (pb : ∀ d ∈ B, 0 ≤ d) :
    (squares A \ squares B).card = (A \ B).card := by
  rw [←squares_difference A B pa pb]
  exact card_squares _ (fun d h => pa d (mem_sdiff.mp h).1)

theorem union_card (A B : Finset ℝ) (pa : ∀ d ∈ A, 0 ≤ d) (pb : ∀ d ∈ B, 0 ≤ d) :
    (squares A ∪ squares B).card = (A ∪ B).card := by
  classical
  have img : squares (A∪B) = squares A ∪ squares B := by unfold squares; rw [image_union]
  rw [←img]
  apply card_squares
  intro d h
  exact (mem_union.mp h).elim (pa d) (pb d)

end Erdos132.RingSquaredSpectra
#print axioms Erdos132.RingSquaredSpectra.spectrum_nonneg
#print axioms Erdos132.RingSquaredSpectra.cross_nonneg
#print axioms Erdos132.RingSquaredSpectra.card_squares
#print axioms Erdos132.RingSquaredSpectra.squares_difference
#print axioms Erdos132.RingSquaredSpectra.difference_card
#print axioms Erdos132.RingSquaredSpectra.union_card
