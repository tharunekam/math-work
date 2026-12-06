import OMAReductions.R_wp_hodge_conjecture_R2
import W863ProjectorSupport
import W863NearestWordImage
import W863PivotThin

/-! Ordinary rational cycles have representatives on a common complex
algebraic support of dimension at most their homological degree. For
each controlled nearest word, quantifier elimination supplies its finite
sign descriptions and the Lipschitz estimate gives the empty interiors.
The support is chosen before the cycle. -/
namespace W863OrdinarySupport

open OMA.S_wp_hodge_conjecture W863NearestRepresentatives W863ClosestTube
open W863PlanePresentation W863RealConeParameters

theorem uniform {n d : ℕ} {X : Set (HSpace n)} (hX : SmoothProj n d X) (j : ℕ) :
    ∃ Y : Set (HSpace n), Y ⊆ X ∧ SmallSupport n j Y ∧
      ∀ c : Chain j (HSpace n), ChainIn X c → IsCycle c →
        ∃ a : Chain j (HSpace n), ChainIn Y a ∧ IsCycle a ∧
          ∃ b : Chain (j+1) (HSpace n), ChainIn X b ∧ boundary j b = c-a := by
  apply uniform_support_of_controlled_word_bounds hX j
  intro P locus v _ s word control
  letI : Nonempty (BarySimplex j) := ⟨_root_.stdSimplex.vertex (0 : Fin (j+1))⟩
  have inside (t : BarySimplex j) : s t ∈ X := by
    rw [locus]
    exact ((word t (s t)).mp rfl).1
  apply W863ProjectorSupport.support_of_thin_columns (fun t => s t) hX.1 inside
  · exact fun p a => W863NearestWordImage.tupleImage_presented word p a
  · intro p a
    exact W863PivotThin.interior_empty_of_subset v s control p a Set.Subset.rfl

/-- The ordinary support step from the second registered reduction. -/
theorem registered : OMA.R_wp_hodge_conjecture_R2.H2 := by
  intro n d X hX k _ _ c hc hz
  obtain ⟨Y,sub,small,represent⟩ := uniform hX (2*k)
  exact ⟨Y,sub,small,represent c hc hz⟩

end W863OrdinarySupport
