import PaletteGraph
import IndependentDistanceClique
import SingleDistanceCodegrees

namespace Erdos132.IndependentPaletteDeficit

open Finset SimpleGraph
open Erdos132.PlanarGram (Plane sqDist)
open Erdos132.ScarceColourCover (spectrum)
open Erdos132.PaletteGraph (graph)
open OMA.S_erdos_132 (pairMultiplicity)
open scoped Classical

noncomputable def covered {ι : Type*} (A : Finset Plane) (v : ι → ℝ) : Finset ℝ :=
  (spectrum A).filter (fun d => d^2 ∈ Set.range v)

noncomputable def omitted {ι : Type*} (A : Finset Plane) (v : ι → ℝ) : Finset ℝ :=
  spectrum A \ covered A v

noncomputable def maxOmitted (A : Finset Plane) (D : Finset ℝ) : ℕ :=
  D.sup (pairMultiplicity A)

theorem clique_free {ι : Type*} (A : Finset Plane) (v : ι → ℝ)
    (ind : AlgebraicIndependent ℚ v) : (graph A (covered A v)).CliqueFree 4 := by
  classical
  intro K clique
  let B := K.image (fun x : A => (x : Plane))
  have size : B.card = 4 := (card_image_of_injective _ Subtype.val_injective).trans clique.card_eq
  have atMost := IndependentDistanceClique.clique_card_le_three v ind B (by
    intro x hx y hy different
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    have unequal : u ≠ w := fun eq => different (congrArg Subtype.val eq)
    have edge : u ≠ w ∧ dist (u:Plane) (w:Plane) ∈ covered A v := clique.isClique hu hw unequal
    exact (mem_filter.mp edge.2).2)
  omega

private theorem total (A : Finset Plane) :
    (∑ d ∈ spectrum A, pairMultiplicity A d) = A.card.choose 2 := by
  classical
  have complete : graph A (spectrum A) = ⊤ := by
    ext x y
    change (x ≠ y ∧ dist (x:Plane) (y:Plane) ∈ spectrum A) ↔ x ≠ y
    constructor
    · exact And.left
    · intro ne
      refine ⟨ne,mem_image.mpr ⟨((x:Plane),(y:Plane)),?_,rfl⟩⟩
      exact mem_offDiag.mpr ⟨x.property,y.property,fun eq => ne (Subtype.ext eq)⟩
  have allEdges : (graph A (spectrum A)).edgeFinset = (⊤ : SimpleGraph A).edgeFinset :=
    edgeFinset_inj.mpr complete
  calc
    _ = (graph A (spectrum A)).edgeFinset.card := (PaletteGraph.count A _).symm
    _ = (⊤ : SimpleGraph A).edgeFinset.card := congrArg Finset.card allEdges
    _ = _ := by simpa only [Fintype.card_coe] using (card_edgeFinset_top_eq_card_choose_two (V := A))

/-- The Turán deficit must be paid by the omitted realized length labels.
Only omitted labels are required to have frequency at most M. -/
theorem palette_budget_general (A : Finset Plane) (T : Finset ℝ) (inside : T ⊆ spectrum A)
    (r : ℕ) (free : (graph A T).CliqueFree (r+1)) (M : ℕ)
    (bound : ∀ d ∈ spectrum A \ T, pairMultiplicity A d ≤ M) :
    A.card.choose 2 ≤ (turanGraph A.card r).edgeFinset.card + M * (spectrum A \ T).card := by
  classical
  let D := spectrum A \ T
  have dis : Disjoint D T := disjoint_left.mpr (fun _ hx ht => (mem_sdiff.mp hx).2 ht)
  have union : D ∪ T = spectrum A := sdiff_union_of_subset inside
  have split : (∑ d ∈ spectrum A, pairMultiplicity A d) =
      (∑ d ∈ D, pairMultiplicity A d) + ∑ d ∈ T, pairMultiplicity A d := by
    calc
      _ = ∑ d ∈ D ∪ T, pairMultiplicity A d := by rw [union]
      _ = _ := sum_union dis
  have cap : (∑ d ∈ D, pairMultiplicity A d) ≤ M * D.card := calc
    _ ≤ ∑ _d ∈ D, M := sum_le_sum bound
    _ = _ := by simp [Nat.mul_comm]
  have kept : (∑ d ∈ T, pairMultiplicity A d) ≤ (turanGraph A.card r).edgeFinset.card := by
    rw [← PaletteGraph.count,card_edgeFinset_turanGraph]
    simpa only [Fintype.card_coe] using (SimpleGraph.CliqueFree.card_edgeFinset_le (r := r) free)
  rw [← total A,split]
  change _ ≤ _ + M * D.card
  omega

theorem palette_budget (A : Finset Plane) (T : Finset ℝ) (inside : T ⊆ spectrum A)
    (free : (graph A T).CliqueFree 4) (M : ℕ)
    (bound : ∀ d ∈ spectrum A \ T, pairMultiplicity A d ≤ M) :
    A.card.choose 2 ≤ (turanGraph A.card 3).edgeFinset.card + M * (spectrum A \ T).card :=
  palette_budget_general A T inside 3 free M bound

theorem budget_max {ι : Type*} (A : Finset Plane) (v : ι → ℝ)
    (ind : AlgebraicIndependent ℚ v) :
    A.card.choose 2 ≤ (turanGraph A.card 3).edgeFinset.card +
      maxOmitted A (omitted A v) * (omitted A v).card := by
  apply palette_budget A (covered A v) (filter_subset _ _) (clique_free A v ind)
  intro d hd
  exact Finset.le_sup (f := pairMultiplicity A) hd

theorem three_part_count (n : ℕ) : (turanGraph n 3).edgeFinset.card = n^2/3 := by
  have rem := Nat.mod_lt n (by decide : 0 < 3)
  have cases : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  have squared : n^2%3 = (n%3)*(n%3)%3 := by
    simpa only [pow_two] using Nat.mul_mod n n 3
  have lower : (n%3)^2 ≤ n^2 := Nat.pow_le_pow_left (Nat.mod_le _ _) _
  rw [card_edgeFinset_turanGraph]
  rcases cases with h | h | h <;> norm_num [h] at squared lower ⊢ <;> omega

/-- The lower bound on the number of omitted labels is entirely numerical,
and holds even for an empty template or palette. -/
theorem explicit_deficit {ι : Type*} (A : Finset Plane) (v : ι → ℝ)
    (ind : AlgebraicIndependent ℚ v) :
    A.card.choose 2 - A.card^2/3 ≤ SingleDistanceCodegrees.absoluteCap A.card * (omitted A v).card := by
  have budget := palette_budget A (covered A v) (filter_subset _ _) (clique_free A v ind)
    (SingleDistanceCodegrees.absoluteCap A.card)
    (fun d _ => SingleDistanceCodegrees.multiplicity_le_absoluteCap A d)
  rw [three_part_count] at budget
  change A.card.choose 2 ≤ A.card^2/3 +
    SingleDistanceCodegrees.absoluteCap A.card * (omitted A v).card at budget
  omega

end Erdos132.IndependentPaletteDeficit
#print axioms Erdos132.IndependentPaletteDeficit.clique_free
#print axioms Erdos132.IndependentPaletteDeficit.palette_budget
#print axioms Erdos132.IndependentPaletteDeficit.budget_max
#print axioms Erdos132.IndependentPaletteDeficit.three_part_count
#print axioms Erdos132.IndependentPaletteDeficit.explicit_deficit
#print axioms Erdos132.IndependentPaletteDeficit.palette_budget_general
