import GramOddResidues
import CriticalRankArithmetic
import IndependentPaletteDeficit
import PopularCircumcenters

namespace Erdos132.PopularSpecialization

open Finset SimpleGraph
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.PaletteGraph (graph)
open Erdos132.TwoRingGeometry (spectrum)
open Erdos132.PopularCircumcenters (popular)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

theorem free_of_local (A : Finset Plane) (T : Finset ℝ) (localBound : ∀ B : Finset Plane,
    (∀ x∈B, ∀ y∈B, x≠y → dist x y ∈ T) → B.card ≤ 3) : (graph A T).CliqueFree 4 := by
  classical
  intro K clique
  let B := K.image (fun x : A => (x : Plane))
  have size : B.card = 4 := (card_image_of_injective _ Subtype.val_injective).trans clique.card_eq
  have small := localBound B (by
    intro x hx y hy diff
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    have ne : u ≠ v := fun eq => diff (congrArg Subtype.val eq)
    exact (clique.isClique hu hv ne).2)
  omega

/-- If the frequent lengths span no four-clique, every omitted edge belongs
to a rare class of size at most n. This gives linear growth. -/
theorem many_of_clique_free (A : Finset Plane) (free : (graph A (popular A)).CliqueFree 4) :
    A.card ≤ 6*(rareDistances A).card+3 := by
  classical
  by_cases small : A.card ≤ 3
  · omega
  have rare_sub : rareDistances A ⊆ spectrum A := filter_subset _ _
  have complement : spectrum A \ popular A = rareDistances A := by
    ext d
    simp only [popular,mem_sdiff]
    constructor
    · tauto
    · intro h
      exact ⟨rare_sub h,fun e => e.2 h⟩
  have scarce_complement : ScarceColourCover.spectrum A \ popular A = rareDistances A := complement
  have count := IndependentPaletteDeficit.palette_budget A (popular A) sdiff_subset free A.card
    (by rw [scarce_complement]; intro d hd; exact (mem_filter.mp hd).2.2)
  rw [scarce_complement,IndependentPaletteDeficit.three_part_count] at count
  have budget : A.card.choose 2 - A.card^2/3 ≤ A.card*(rareDistances A).card := by omega
  have low := CriticalRankArithmetic.excess A.card (by omega)
  have upper := low.trans (Nat.mul_le_mul_left 6 budget)
  have rearr : A.card*(A.card-3) ≤ A.card*(6*(rareDistances A).card) := by
    nlinarith only [upper]
  by_contra! high
  exact (not_lt_of_ge rearr) (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))

theorem common_residue {R K : Type*} [CommRing R] [CommRing K] (realize : R →+* ℝ)
    (faithful : Function.Injective realize) (test : R →+* K) (scale : ℝ) (hs : scale ≠ 0)
    (t : K) (survives : 4*t^3 ≠ 0) (A : Finset Plane)
    (all : ∀ d∈popular A, GramSpecialization.lifts realize test scale t (d^2)) :
    A.card ≤ 6*(rareDistances A).card+3 := by
  apply many_of_clique_free A (free_of_local A (popular A) ?_)
  intro B cover
  exact GramSpecialization.clique_card_le_three realize faithful test scale hs t survives B
    (fun x hx y hy ne => all _ (cover x hx y hy ne))

theorem independent_ratios {ι : Type*} (v : ι → ℝ) (ind : AlgebraicIndependent ℚ v)
    (scale : ℝ) (hs : scale ≠ 0) (A : Finset Plane)
    (all : ∀ d∈popular A, d^2=scale ∨ ∃ i, d^2=scale*v i) :
    A.card ≤ 6*(rareDistances A).card+3 := by
  apply many_of_clique_free A (free_of_local A (popular A) ?_)
  intro B cover
  exact GramSpecialization.normalized_clique v ind scale hs B
    (fun x hx y hy ne => all _ (cover x hx y hy ne))

private theorem odd_square (x : ZMod 8) : (2*x+1)^2=1 := by
  have all : ∀ z : ZMod 8, (2*z+1)^2=1 := by decide +kernel
  exact all x

/-- The sites may have arbitrary real coordinates. Only frequent lengths
are assumed to be odd integer multiples of a common scale. -/
theorem odd_multiples (A : Finset Plane) (unit : ℝ) (hu : unit ≠ 0)
    (all : ∀ d∈popular A, ∃ k : ℤ, d=unit*(2*(k:ℝ)+1)) :
    A.card ≤ 6*(rareDistances A).card+3 := by
  apply common_residue (Int.castRingHom ℝ) (by
      intro x y eq
      change (x : ℝ) = (y : ℝ) at eq
      exact_mod_cast eq)
    (Int.castRingHom (ZMod 8)) (unit^2) (pow_ne_zero _ hu) (1 : ZMod 8) (by decide +kernel) A
  intro d hd
  obtain ⟨k,hk⟩ := all d hd
  refine ⟨(2*k+1)^2,?_,?_⟩
  · rw [hk]
    change _ = _ * (((2*k+1)^2 : ℤ) : ℝ)
    push_cast
    ring
  · change (((2*k+1)^2 : ℤ) : ZMod 8) = 1
    push_cast
    exact odd_square _

/-- This also treats two different residues modulo eight, provided all
popular squared lengths have one odd residue modulo four. -/
theorem odd_squared_residue (A : Finset Plane) (scale : ℝ) (hs : scale ≠ 0) (u : ℤ)
    (all : ∀ d∈popular A, ∃ k : ℤ, d^2=scale*((2*u+1+4*k:ℤ):ℝ)) :
    A.card ≤ 6*(rareDistances A).card+3 := by
  apply many_of_clique_free A (free_of_local A (popular A) ?_)
  intro B cover
  exact GramOddResidues.clique_card_le_three scale hs u B
    (fun x hx y hy ne => all _ (cover x hx y hy ne))

theorem two_of_odd_multiples (A : Finset Plane) (unit : ℝ) (hu : unit ≠ 0)
    (all : ∀ d∈popular A, ∃ k : ℤ, d=unit*(2*(k:ℝ)+1)) (large : 10 ≤ A.card) :
    2 ≤ (rareDistances A).card := by
  have bound := odd_multiples A unit hu all
  omega

end Erdos132.PopularSpecialization
#print axioms Erdos132.PopularSpecialization.free_of_local
#print axioms Erdos132.PopularSpecialization.many_of_clique_free
#print axioms Erdos132.PopularSpecialization.common_residue
#print axioms Erdos132.PopularSpecialization.independent_ratios
#print axioms Erdos132.PopularSpecialization.odd_multiples
#print axioms Erdos132.PopularSpecialization.two_of_odd_multiples
#print axioms Erdos132.PopularSpecialization.odd_squared_residue
