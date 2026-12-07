import QuadraticSignMetric

namespace Erdos132.QuadraticSignSimilarity
open QuadraticSignMetric QuadraticSignPhysical

/-- The physical coordinate and sign conclusion is invariant under the
unknown common scale of all squared distances. There is no need to fix
a preferred original unit distance or enumerate noncollinear anchors. -/
theorem chart {S : Set ℂ} (a b : ℂ) (ha : a∈S) (hb : b∈S) (distinct : b≠a)
    (unit : ℝ) (nonzero : unit≠0)
    (scaled : ∀x∈S,∀y∈S,∃q : ℚ,Complex.normSq (x-y)=unit*(q:ℝ)) :
    ∃d : ℕ,0<d ∧ Squarefree d ∧ ∀z∈S,∃u v : ℚ,z=a+(b-a)*point d u v := by
  let L := b-a
  have nz : L≠0 := sub_ne_zero.mpr distinct
  let f := fun z : ℂ => (z-a)/L
  let T := f '' S
  have h0 : 0∈T := ⟨a,ha,by simp [f]⟩
  have h1 : 1∈T := ⟨b,hb,by dsimp [f,L]; exact div_self nz⟩
  obtain ⟨r,ref⟩ := scaled b hb a ha
  change Complex.normSq L=unit*(r:ℝ) at ref
  have rnz : (r:ℝ)≠0 := by
    intro zero
    exact nz (Complex.normSq_eq_zero.mp (by rw [ref,zero,mul_zero]))
  have normed : RationalSquares T := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    obtain ⟨q,hq⟩ := scaled x hx y hy
    refine ⟨q/r,?_⟩
    have diff : f x-f y=(x-y)/L := by dsimp [f]; ring
    rw [diff,Complex.normSq_div,ref,hq,Rat.cast_div]
    field_simp [nonzero,rnz]
  obtain ⟨d,positive,sf,all⟩ := coordinates h0 h1 normed
  refine ⟨d,positive,sf,?_⟩
  intro z hz
  obtain ⟨u,v,eq⟩ := all (f z) ⟨z,hz,rfl⟩
  have reconstruct := (div_eq_iff nz).mp eq
  change z-a=point d u v*(b-a) at reconstruct
  exact ⟨u,v,by linear_combination reconstruct⟩

/-- Every configuration with commensurate squared intersite distances
admits a sign-valued Krull domination on its actual directed equal-edge
ratios. Even infinite sets and sets with at most one site are covered. -/
theorem signed {S : Set ℂ} (unit : ℝ) (nonzero : unit≠0)
    (scaled : ∀x∈S,∀y∈S,∃q : ℚ,Complex.normSq (x-y)=unit*(q:ℝ)) :
    ∃V : ValuationSubring ℂ,∀a∈S,∀b∈S,∀x∈S,∀y∈S,
      b≠a→dist x y=dist a b→SignedKrullLevel.SignedRatio V.valuation (y-x) (b-a) := by
  classical
  by_cases two : ∃a∈S,∃b∈S,b≠a
  · obtain ⟨a,ha,b,hb,ne⟩ := two
    obtain ⟨d,dp,sf,coordinates⟩ := chart a b ha hb ne unit nonzero scaled
    exact from_sites d dp sf S a (b-a) (sub_ne_zero.mpr ne) coordinates
  · refine ⟨⊤,?_⟩
    intro a ha b hb _ _ _ _ ne _
    exact False.elim (two ⟨a,ha,b,hb,ne⟩)

end Erdos132.QuadraticSignSimilarity
#print axioms Erdos132.QuadraticSignSimilarity.chart
#print axioms Erdos132.QuadraticSignSimilarity.signed
