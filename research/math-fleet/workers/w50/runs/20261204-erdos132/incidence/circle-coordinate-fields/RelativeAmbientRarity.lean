import AmbientNewLabels
import RelativeRarePersistence

namespace Erdos132.RelativeAmbientRarity
open Finset CircleFieldStep CircleFieldTower ArbitraryFieldRows FrequentInsertion
open ConstructibleRare (planar chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical ComplexConjugate

/-- Total old-palette spokes, summed across every selected label, at
a nonquadratic field insertion. -/
theorem old_palette (K : IntermediateField ℚ ℂ) (B : Finset ℂ) (p : ℂ)
    (no : OutsideQuadratics K p) (bk : ∀ x ∈ B, x ∈ K) (ck : ∀ x ∈ B, conj x ∈ K)
    (P : Finset ℝ) (sub : P ⊆ labels (planar B)) :
    (∑ d∈P,(row (planar B) (chart p) d).card) ≤ 1 := by
  classical
  rw [AmbientPairCharge.row_sum]
  let T := B.filter fun z => value p z∈K
  let e := chart.toLinearEquiv.toEquiv.toEmbedding
  have inc : ((planar B).filter fun x => dist (chart p) x ∈ P) ⊆ T.map e := by
    intro x hx
    obtain ⟨xb,dx⟩ := mem_filter.mp hx
    obtain ⟨z,zb,rfl⟩ := mem_map.mp xb
    have hit : dist p z ∈ P := (chart.dist_map p z) ▸ dx
    have k := RelativeRarePersistence.label_known K B bk ck (sub hit)
    exact mem_map.mpr ⟨z,mem_filter.mpr ⟨zb,k⟩,rfl⟩
  have cap := card_le_card inc
  rw [card_map] at cap
  exact cap.trans (old_one K B p no bk ck)

/-- In any ambient configuration including t further completely arbitrary
sites, at most t newly born labels can fail to be canonically rare. -/
theorem weighted (s : ℕ) (U : ℕ → Finset ℂ) (K : ℕ → IntermediateField ℚ ℂ)
    (p : ℕ → ℂ) (E : Finset Plane) (dis : Disjoint (planar (U s)) E)
    (two : 2 ≤ (U 0).card) (step : ∀ j < s, U (j+1)=insert (p j) (U j))
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    s*(U 0).card+RelativeMirrorBudget.triangular s ≤
      (rareDistances (planar (U s) ∪ E)).card + E.card+
        (∑ j ∈ range s, RelativeMirrorBudget.debit (K j) (U j) (p j))*BaseReflectionCapacity.capacity (U 0) := by
  classical
  have sz (B : Finset ℂ) : (planar B).card=B.card := card_map _
  have counts (i : ℕ) (hi : i ≤ s) : (U i).card=(U 0).card+i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i<s := by omega
      have out : p i ∉ U i := fun h => RelativeRarePersistence.outside (no i lt) (bk i lt _ h)
      rw [step i lt,card_insert_of_notMem out,ih (by omega)] <;> omega
  have transfer (j : ℕ) (hj : j < s) :
      planar (U (j+1))=insert (chart (p j)) (planar (U j)) := by simp [step j hj,planar]
  have growth := AmbientNewLabels.counted (fun j => planar (U j)) (fun j => chart (p j)) s E
    (by simpa only [sz] using two) (by simpa only [sz] using counts s le_rfl)
    dis transfer (fun j hj => RelativeRarePersistence.row_at_most_two (K j) (U j) (p j)
      (no j hj) (bk j hj) (ck j hj))
    (fun j hj => old_palette (K j) (U j) (p j) (no j hj) (bk j hj) (ck j hj))
  have pal (B : Finset ℂ) : (labels (planar B)).card=(spectrum B).card := by
    unfold labels
    rw [ConstructibleRare.labels,actual_card]
  dsimp only at growth
  simp only [pal] at growth
  have sharp := FixedBaseRelativeBudget.distances s U K p two step no bk ck
  omega

end Erdos132.RelativeAmbientRarity
#print axioms Erdos132.RelativeAmbientRarity.old_palette
#print axioms Erdos132.RelativeAmbientRarity.weighted
