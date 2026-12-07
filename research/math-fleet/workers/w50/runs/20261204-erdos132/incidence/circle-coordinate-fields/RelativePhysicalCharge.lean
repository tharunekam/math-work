import RelativeAmbientRarity
import AmbientFieldRankCharge

namespace Erdos132.RelativeAmbientRarity
open Finset CircleFieldStep CircleFieldTower ArbitraryFieldRows FrequentInsertion
open ConstructibleRare (planar chart)
open OMA.S_erdos_132 (rareDistances)
open scoped Classical ComplexConjugate

theorem physical_charge (s : ℕ) (U : ℕ → Finset ℂ) (K : ℕ → IntermediateField ℚ ℂ)
    (p : ℕ → ℂ) (E : Finset Plane) (dis : Disjoint (planar (U s)) E)
    (two : 2 ≤ (U 0).card) (step : ∀ j < s, U (j+1)=insert (p j) (U j))
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) :
    ∀ q : ℕ, (planar (U s) ∪ E).card=q+1 →
      2*q*(spectrum (U s)).card+E.card*(E.card+1) ≤
        2*q*((spectrum (U 0)).card+(rareDistances (planar (U s) ∪ E)).card)+2*s+
          2*E.card*(planar (U s) ∪ E).card := by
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
  have growth := AmbientNewLabels.charge (fun j => planar (U j)) (fun j => chart (p j)) s E
    (by simpa only [sz] using two) (by simpa only [sz] using counts s le_rfl)
    dis transfer (fun j hj => RelativeRarePersistence.row_at_most_two (K j) (U j) (p j)
      (no j hj) (bk j hj) (ck j hj))
    (fun j hj => old_palette (K j) (U j) (p j) (no j hj) (bk j hj) (ck j hj))
  have pal (B : Finset ℂ) : (labels (planar B)).card=(spectrum B).card := by
    unfold labels
    rw [ConstructibleRare.labels,actual_card]
  simpa only [pal] using growth.2

theorem selected_mass (s : ℕ) (U : ℕ → Finset ℂ) (K : ℕ → IntermediateField ℚ ℂ)
    (p : ℕ → ℂ) (E : Finset Plane) (dis : Disjoint (planar (U s)) E)
    (two : 2 ≤ (U 0).card) (step : ∀ j < s, U (j+1)=insert (p j) (U j))
    (no : ∀ j < s, OutsideQuadratics (K j) (p j))
    (bk : ∀ j < s, ∀ x ∈ U j, x ∈ K j) (ck : ∀ j < s, ∀ x ∈ U j, conj x ∈ K j) (d q : ℕ)
    (rank : d≤(RelativeFieldGenerators.generators K U p s).card)
    (size : (planar (U s) ∪ E).card=q+1) :
    (U 0).card*((U 0).card-1)+q*(U 0).card*d+s*(s+2*(U 0).card-3)+
      2*q*RelativeMirrorBudget.triangular s ≤
      (planar (U s) ∪ E).card*q+2*q*(rareDistances (planar (U s) ∪ E)).card := by
  classical
  have sz (B : Finset ℂ) : (planar B).card=B.card := card_map _
  have counts (i : ℕ) (hi : i ≤ s) : (U i).card=(U 0).card+i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i<s := by omega
      have out : p i ∉ U i := fun h => RelativeRarePersistence.outside (no i lt) (bk i lt _ h)
      rw [step i lt,card_insert_of_notMem out,ih (by omega)] <;> omega
  have points : (planar (U s) ∪ E).card=(U 0).card+s+E.card := by
    rw [Finset.card_union_of_disjoint dis, sz, counts s le_rfl]
  have joint := RelativeFieldGenerators.card K U p s
  have combined := (Nat.add_le_add_right rank _).trans joint
  have charges := physical_charge s U K p E dis two step no bk ck q size
  have palette := FixedBaseRelativeBudget.distances s U K p two step no bk ck
  exact AmbientFieldRankCharge.arithmetic two points size combined (BaseReflectionCapacity.upper _) palette charges

end Erdos132.RelativeAmbientRarity
#print axioms Erdos132.RelativeAmbientRarity.physical_charge
#print axioms Erdos132.RelativeAmbientRarity.selected_mass
