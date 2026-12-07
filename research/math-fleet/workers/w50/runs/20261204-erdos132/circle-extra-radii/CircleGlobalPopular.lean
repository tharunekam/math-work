import CircleSingleObserver
namespace Erdos132.CircleOutlierBudget
open Finset
open Erdos132.CircleIncidence (Plane)
open Erdos132.TwoRingGeometry (spectrum cross multiplicity_on_circle)
open Erdos132.PinnedIncidences (edges twice_multiplicity)
open OMA.S_erdos_132 (rareDistances pairMultiplicity)
open scoped Classical

/-- Old and new popular values draw on disjoint subsets of X's unordered
pairs. Erasing the possible centre-spoke value once leaves the same k+1
edge requirement for every remaining value. -/
theorem single_charge (B X : Finset Plane) (disjoint : Disjoint B X)
    (o : Plane) (r : ℝ) (shell : ∀b∈B,dist b o=r) (small : 2*X.card≤B.card)
    (I : ℕ) (overlap : ∀q∈X,q≠o → ((spokes B q) ∩ spectrum B).card≤I) :
    2*((X.card+1)*((popularPart (B∪X) (spectrum (B∪X))).erase r).card) ≤
      2*(2*X.card*I)+X.card*(X.card-1) := by
  classical
  let A := B∪X
  let L := (popularPart A (spectrum A)).erase r
  let O := L.filter (fun d => d∈spectrum B)
  have size : A.card=B.card+X.card := card_union_of_disjoint disjoint
  have one (d : ℝ) (hd : d∈L) : X.card+1 ≤ pairMultiplicity X d+
      (if d∈spectrum B then (cross B X d).card else 0) := by
    have freq : A.card<pairMultiplicity A d := (mem_filter.mp (mem_erase.mp hd).2).2
    have upper := union_multiplicity B X d
    change pairMultiplicity A d≤_ at upper
    by_cases core : d∈spectrum B
    · rw [if_pos core]
      have internal := multiplicity_on_circle B o r d shell
      omega
    · rw [if_neg core,add_zero]
      have absent : edges B d=∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro e he
        obtain ⟨off,eq⟩ := mem_filter.mp he
        exact core (mem_image.mpr ⟨e,off,eq⟩)
      have empty := twice_multiplicity B d
      rw [absent,card_empty] at empty
      have few := cross_cap B X o r shell (mem_erase.mp hd).1
      omega
  have summed := sum_le_sum one
  rw [sum_add_distrib] at summed
  have constant : (∑_d∈L,(X.card+1))=(X.card+1)*L.card := by simp [Nat.mul_comm]
  rw [constant] at summed
  have selected : (∑d∈O,(cross B X d).card) =
      ∑d∈L,(if d∈spectrum B then (cross B X d).card else 0) := by
    simp only [O,sum_filter]
  have old := charged_spokes B X o r shell O (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_erase.mp (mem_filter.mp h).1).1) I overlap
  have pool := palette_mass X L
  change 2*((X.card+1)*L.card) ≤ 2*(2*X.card*I)+X.card*(X.card-1)
  omega

/-- Twice the number of globally frequent distances is at most 4I+k+1. -/
theorem few_popular (B X : Finset Plane) (disjoint : Disjoint B X)
    (o : Plane) (r : ℝ) (shell : ∀b∈B,dist b o=r) (nonempty : X.Nonempty)
    (small : 2*X.card≤B.card) (I : ℕ)
    (overlap : ∀q∈X,q≠o → ((spokes B q) ∩ spectrum B).card≤I) :
    2*(popularPart (B∪X) (spectrum (B∪X))).card≤4*I+X.card+1 := by
  classical
  let F := popularPart (B∪X) (spectrum (B∪X))
  let L := F.erase r
  have count := single_charge B X disjoint o r shell small I overlap
  change 2*((X.card+1)*L.card)≤2*(2*X.card*I)+X.card*(X.card-1) at count
  have low : 2*L.card ≤ 4*I+(X.card-1) := by
    by_contra! h
    have hmul := Nat.mul_lt_mul_of_pos_left h (show 0<X.card+1 by omega)
    nlinarith only [hmul,count,Nat.zero_le I,Nat.zero_le (X.card-1)]
  have pos := card_pos.mpr nonempty
  have one : F.card≤L.card+1 := by
    by_cases present : r∈F
    · have eq : L.card=F.card-1 := card_erase_of_mem present
      omega
    · have eq : L=F := erase_eq_of_notMem present
      rw [eq]
      omega
  change 2*F.card ≤ 4*I+X.card+1
  omega

end Erdos132.CircleOutlierBudget
#print axioms Erdos132.CircleOutlierBudget.single_charge
#print axioms Erdos132.CircleOutlierBudget.few_popular
