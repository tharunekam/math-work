import TwoThirdsCircle

namespace Erdos132.NearConvex

open Finset
open CircleIncidence (Plane)
open TwoRingGeometry (spectrum)
open OMA.S_erdos_132 (pairMultiplicity rareDistances)
open scoped Classical

def extreme (C : Finset Plane) : Prop := ∀ x∈C, x∉convexHull ℝ (↑(C.erase x) : Set Plane)

theorem extreme_mono {C S : Finset Plane} (sub : S⊆C) (original : extreme C) : extreme S := by
  intro x hx interior
  apply original x (sub hx)
  refine convexHull_mono ?_ interior
  intro y hy
  obtain ⟨outside,within⟩ := Finset.mem_erase.mp hy
  exact Finset.mem_erase.mpr ⟨outside,sub within⟩

theorem spectrum_mono {C S : Finset Plane} (sub : S⊆C) : spectrum S⊆spectrum C := by
  intro d hd
  obtain ⟨⟨x,y⟩,off,rfl⟩ := Finset.mem_image.mp hd
  obtain ⟨hx,hy,ne⟩ := Finset.mem_offDiag.mp off
  exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_offDiag.mpr ⟨sub hx,sub hy,ne⟩,rfl⟩

/-- Erasing a suitable vertex destroys the unique pair at a singleton distance. -/
theorem singleton_erase {A : Finset Plane} {d : ℝ} (realized : d∈spectrum A)
    (once : pairMultiplicity A d≤1) : ∃u∈A,d∉spectrum (A.erase u) := by
  classical
  obtain ⟨⟨u,v⟩,uv,len⟩ := Finset.mem_image.mp realized
  obtain ⟨hu,hv,ne⟩ := Finset.mem_offDiag.mp uv
  have few := PinnedIncidences.twice_multiplicity A d
  have first : (u,v) ∈ PinnedIncidences.edges A d := Finset.mem_filter.mpr ⟨uv,len⟩
  have second : (v,u) ∈ PinnedIncidences.edges A d := Finset.mem_filter.mpr
    ⟨Finset.mem_offDiag.mpr ⟨hv,hu,ne.symm⟩,(dist_comm v u).trans len⟩
  refine ⟨u,hu,?_⟩
  intro remains
  obtain ⟨⟨x,y⟩,off,distEq⟩ := Finset.mem_image.mp remains
  obtain ⟨hx,hy,apart⟩ := Finset.mem_offDiag.mp off
  obtain ⟨nx,xA⟩ := Finset.mem_erase.mp hx
  obtain ⟨ny,yA⟩ := Finset.mem_erase.mp hy
  have third : (x,y) ∈ PinnedIncidences.edges A d := Finset.mem_filter.mpr
    ⟨Finset.mem_offDiag.mpr ⟨xA,yA,apart⟩,distEq⟩
  have count := Finset.two_lt_card.mpr
    ⟨(u,v),first,(v,u),second,(x,y),third,fun eq => ne (congrArg Prod.fst eq),
      fun eq => nx (congrArg Prod.fst eq).symm,fun eq => ny (congrArg Prod.snd eq).symm⟩
  omega

/-- The small-spectrum convex classification is the independent geometric input. -/
def ConvexCircleCore : Prop := ∀ C : Finset Plane, extreme C → 8≤C.card →
  (spectrum C).card≤C.card/2 → ∃ B ⊆ C, C.card≤B.card+1 ∧
    ∃ o : Plane, ∃ r : ℝ, 0<r ∧ ∀x∈B,dist o x=r

theorem two_rare_of_convex_core (classify : ConvexCircleCore) (A S : Finset Plane)
    (min : 5 ≤ A.card) (sub : S⊆A) (near : A.card ≤ S.card+1) (strict : extreme S) :
    2 ≤ (rareDistances A).card := by
  classical
  by_cases eight : A.card≤8
  · exact SmallCardinalities.five_through_eight A min eight
  by_cases nine : A.card=9
  · exact NineTenComplete.nine_and_ten.1 A nine
  by_cases ten : A.card=10
  · exact (NineTenComplete.nine_and_ten.2 A ten).2
  have big : 11≤A.card := by omega
  by_contra! failure
  have rare : (rareDistances A).card≤1 := by omega
  have budget := FrequencyBudget.distinct_lt_rare_add_half A (by omega)
  change (spectrum A).card<(rareDistances A).card+A.card/2 at budget
  have upper := Finset.card_le_card sub
  have use (C : Finset Plane) (inside : C⊆A) (conv : extreme C) (large : A.card≤C.card+2)
      (pal : (spectrum C).card≤C.card/2) : False := by
    obtain ⟨B,bc,close,o,r,positive,shell⟩ := classify C conv (by omega) pal
    have yes := TwoThirdsCircle.two_rare A B o r min (fun ⦃y⦄ h => inside (bc h))
      positive shell (by omega)
    omega
  by_cases room : (spectrum A).card≤S.card/2
  · exact use S sub strict (by omega) ((Finset.card_le_card (spectrum_mono sub)).trans room)
  have even : A.card=2*(A.card/2) := by omega
  have tight : (spectrum A).card=A.card/2 := by omega
  obtain ⟨d,used,once⟩ := AngularChordMultiplicity.singleton_of_tight (by omega) even tight rare
  obtain ⟨u,hu,absent⟩ := singleton_erase used once
  let C := S.erase u
  have insideS : C⊆S := Finset.erase_subset _ _
  have insideA : C⊆A.erase u := by
    intro y h
    obtain ⟨ne,yS⟩ := Finset.mem_erase.mp h
    exact Finset.mem_erase.mpr ⟨ne,sub yS⟩
  have count : S.card≤C.card+1 := by
    by_cases um : u∈S
    · simp only [C,Finset.card_erase_of_mem um]; omega
    · simp only [C,Finset.erase_eq_of_notMem um]; omega
  have contain : spectrum C ⊆ (spectrum A).erase d := by
    intro e he
    refine Finset.mem_erase.mpr ⟨?_,spectrum_mono (fun ⦃y⦄ h => sub (insideS h)) he⟩
    intro eq
    exact absent (eq ▸ spectrum_mono insideA he)
  have less := Finset.card_le_card contain
  rw [Finset.card_erase_of_mem used] at less
  exact use C (fun ⦃y⦄ h => sub (insideS h)) (extreme_mono insideS strict) (by omega) (by omega)

#print axioms singleton_erase
#print axioms two_rare_of_convex_core

end Erdos132.NearConvex
