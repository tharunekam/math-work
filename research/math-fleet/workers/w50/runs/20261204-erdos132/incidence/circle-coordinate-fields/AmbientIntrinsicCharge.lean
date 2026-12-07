import RelativePhysicalCharge
import IntrinsicRelativeRank

namespace Erdos132.AmbientIntrinsicCharge
open Finset CircleFieldStep CircleFieldTower IntrinsicRelativeRank
open ConstructibleRare (planar)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical ComplexConjugate

/-- A relative transcendence-degree lower bound over any conjugation-stable
algebraically closed coordinate field yields a bound on actual ambient rarity. -/
theorem retained (F : IntermediateField ℚ ℂ) (B A : Finset ℂ)
    (cl : IsAlgClosed F) (st : ∀ z ∈ F, conj z∈F)
    (sub : B⊆A) (two : 2≤B.card) (base : ∀z∈B,z∈F) (d q : ℕ)
    (count : A.card=q+1)
    (rank : (d:Cardinal) ≤ (AlgebraicIndependent.matroid F ℂ).cRk (spectrum A : Set ℂ)) :
    B.card*(B.card-1)+q*B.card*d ≤ A.card*q+2*q*(rareDistances (planar A)).card := by
  classical
  obtain ⟨w⟩ := RelativeFiniteTower.exists_walk F B A cl st sub base
  have covered : (spectrum A : Set ℂ) ⊆ (w.K w.s : Set ℂ) :=
    fun z hz => RelativeSquaredDistanceField.all_lengths A (w.K w.s) w.cover z hz
  have dim := RelativeCoordinateRank.coordinate_rank w.K w.U w.p w.s _ covered
    w.minimal w.nonquadratic w.known w.conjugates
  rw [w.field0] at dim
  have rk : d≤(RelativeFieldGenerators.generators w.K w.U w.p w.s).card := by
    exact_mod_cast rank.trans dim
  let P := planar (w.U w.s)
  let E := planar A \ P
  have incl : P⊆planar A := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
    exact mem_map.mpr ⟨y,w.subset hy,rfl⟩
  have dis : Disjoint P E := disjoint_left.mpr
    (fun _ hp he => (mem_sdiff.mp he).2 hp)
  have span : P ∪ E = planar A := by
    ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hp|he
      · exact incl hp
      · exact (mem_sdiff.mp he).1
    · intro hx
      by_cases h : x∈P
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hx,h⟩)
  have points : (planar A).card=A.card := card_map _
  have total : (P∪E).card=q+1 := by rw [span,points,count]
  have h := RelativeAmbientRarity.selected_mass w.s w.U w.K w.p E dis
    (by simpa only [w.sites0] using two) w.step w.nonquadratic w.known w.conjugates d q rk total
  change (w.U 0).card*((w.U 0).card-1)+q*(w.U 0).card*d+
    w.s*(w.s+2*(w.U 0).card-3)+2*q*RelativeMirrorBudget.triangular w.s ≤
    (P∪E).card*q+2*q*(rareDistances (P∪E)).card at h
  rw [w.sites0,span,points] at h
  omega

end Erdos132.AmbientIntrinsicCharge
#print axioms Erdos132.AmbientIntrinsicCharge.retained
