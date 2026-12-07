import FreshDistanceBudget
import RelativeSimilarityCapacity

namespace Erdos132.IntrinsicFreshRarity
open Finset FrequentInsertion FreshDistanceBudget RelativeMirrorBudget BaseReflectionCapacity
open CircleFieldTower IntrinsicRelativeRank
open ConstructibleRare (planar)
open scoped Classical

/-- Parity-sensitive bounds for actual rare lengths outside a prescribed
base palette. The ranks concern Euclidean squared distances; the output
counts ordinary positive Euclidean lengths in the full set. -/
theorem parity (B A : Finset ℂ) (sub : B ⊆ A) (two : 2≤B.card) (r : ℕ) :
    let h := B.card
    let n := A.card
    let k := A.card-B.card
    let T := (rareFresh (planar B) (planar A)).card
    ((((2*r : ℕ) : Cardinal) ≤ rank B A) →
      (n+1)*(r*h+triangular r) ≤ n*T+k*h+triangular k) ∧
    ((((2*r+1 : ℕ) : Cardinal) ≤ rank B A) →
      (n+1)*((r+1)*h+triangular (r+1)) ≤ n*T+k*h+triangular k+(n+1)*capacity B) := by
  classical
  dsimp only
  have incl : planar B ⊆ planar A := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_map.mp hp
    exact mem_map.mpr ⟨z,sub hz,rfl⟩
  have pts (U : Finset ℂ) : (planar U).card=U.card := card_map _
  have lengths (U : Finset ℂ) : (labels (planar U)).card=(spectrum U).card := by
    unfold labels
    rw [ConstructibleRare.labels,actual_card]
  have f : (fresh (planar B) (planar A)).card+(spectrum B).card=(spectrum A).card := by
    simpa only [fresh,←lengths] using (card_sdiff_add_card_eq_card (labels_mono incl))
  have outside : (planar A \ planar B).card=A.card-B.card := by
    rw [card_sdiff_of_subset incl,pts,pts]
  have budget := FreshDistanceBudget.count (planar B) (planar A) incl
  simp only [outside,pts] at budget
  have growth := RelativeSimilarityCapacity.arbitrary_base B A sub two r
  constructor
  · intro dimension
    have bound := growth.1 dimension
    have lower : r*B.card+triangular r ≤ (fresh (planar B) (planar A)).card := by omega
    exact (Nat.mul_le_mul_left (A.card+1) lower).trans budget
  · intro dimension
    have bound := growth.2 dimension
    have lower : (r+1)*B.card+triangular (r+1) ≤
        (fresh (planar B) (planar A)).card+capacity B := by omega
    have scaled := Nat.mul_le_mul_left (A.card+1) lower
    rw [Nat.mul_add] at scaled
    exact scaled.trans (Nat.add_le_add_right budget _)

theorem positive_rank (B A : Finset ℂ) (sub : B ⊆ A) (two : 2≤B.card)
    (dimension : 1 ≤ rank B A) :
    (A.card+1)*B.card ≤
      A.card*(rareFresh (planar B) (planar A)).card+
      (A.card-B.card)*B.card+triangular (A.card-B.card)+(A.card+1)*capacity B := by
  have h := (parity B A sub two 0).2 (by simpa using dimension)
  simpa [triangular] using h

end Erdos132.IntrinsicFreshRarity
#print axioms Erdos132.IntrinsicFreshRarity.parity
#print axioms Erdos132.IntrinsicFreshRarity.positive_rank
