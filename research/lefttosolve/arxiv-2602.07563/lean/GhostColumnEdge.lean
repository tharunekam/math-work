import GhostPhysicalColumnEdge
import GhostColumnAssembly
import GhostColumnCount
import GhostColumnSymmetry

noncomputable section
open MeasureTheory Set
open scoped BigOperators

namespace WastlundGhostColumnEdge
open WastlundExponentialBoard WastlundGhostBoardLimit WastlundGhostBoardStages
open WastlundGhostColumnAveraging WastlundGhostPhysicalColumnEdge WastlundGhostColumnAssembly
open WastlundGhostPhysicalTriangle WastlundGhostBoardMatchingLimit WastlundGhostSwitch

theorem actual {m c j : ℕ} (hm : j+1 ≤ m) (hc : j ≤ c) (b : Fin (c+1)) (z : ℂ) (d : ℕ)
    (ht : max z.re 0 * ratio (j+1) m (c+1) < 1) :
    ((c+1:ℕ):ℂ)*mixedCoefficient m (c+1) j d b z =
    ((c+1:ℕ):ℂ)*(∫ a, cubeSum d (smallV m c j d b z) a ∂boardLaw m (c+1)) +
      ((d+1:ℕ):ℂ)*z*coefficient m (c+1) (j+1) (d+1) z := by
  classical
  let M := mixedV m c j d b z
  let D := smallV m c j d b z
  let L := fullV m c j (d+1) z
  let K := (Finset.univ : Finset (Fin (c+1))).powersetCard d
  let K' := (Finset.univ : Finset (Fin (c+1))).powersetCard (d+1)
  have hsub (S : Finset (Fin (c+1))) (hS : S.card=d) :
      avg M S - avg D S = if b∉S then z*avg L (insert b S) else 0 := by
    subst d
    by_cases hb : b∈S
    · simpa only [hb,not_true_eq_false,if_false] using containing (m:=m) (j:=j) b S hb z
    · simpa only [hb,not_false_eq_true,if_true] using avoiding hm hc b S hb z ht
  have he := WastlundGhostColumnCount.sumEdge d b z (avg M) (avg D) (avg L) hsub
  have hshare : WastlundGhostColumnShare.marked (d+1) (avg L) b =
      (((d+1:ℕ):ℂ)/((c+1:ℕ):ℂ)) * ∑ S ∈ K',avg L S :=
    WastlundGhostColumnSymmetry.share (m:=m) (j+1) (d+1) z b
  rw [hshare] at he
  have hs := deletedCompetitor hm hc univ b
  have hl := fullCompetitor hm (Nat.succ_le_succ hc) (univ : Set (Fin (c+1)))
  have hq := ratio_nonnegative (j+1) m (c+1)
  change ((c+1:ℕ):ℂ)*(∫ a, cubeSum d M a ∂boardLaw m (c+1)) =
    ((c+1:ℕ):ℂ)*(∫ a,cubeSum d D a ∂boardLaw m (c+1)) +
      ((d+1:ℕ):ℂ)*z*(∫ a,cubeSum (d+1) L a ∂boardLaw m (c+1))
  rw [sumAverage (mixedBounds _ _ z d hq hs hl) ht,
    sumAverage (recordedBounds _ z d hq hs) ht,sumAverage (recordedBounds _ z (d+1) hq hl) ht]
  change ((c+1:ℕ):ℂ)*(∑ S ∈ K, avg M S) = ((c+1:ℕ):ℂ)*(∑ S ∈ K, avg D S) +
    ((d+1:ℕ):ℂ)*z*(∑ S ∈ K',avg L S)
  change (∑ S ∈ K,avg M S) - (∑ S ∈ K,avg D S) =
    z*((((d+1:ℕ):ℂ)/((c+1:ℕ):ℂ))*(∑ S ∈ K',avg L S)) at he
  have hne : ((c+1:ℕ):ℂ)≠0 := by exact_mod_cast Nat.succ_ne_zero c
  field_simp [hne] at he
  linear_combination he

theorem stage {k m n j : ℕ} (hi : j+1 ≤ k) (hm : k ≤ m) (hn : k ≤ n)
    (z : ℂ) (hz : ‖z‖ < (m:ℝ)*n/k) (d : ℕ)
    (project : (∫ a, cubeSum d (smallV m (n-k+j) j d ⟨0,Nat.zero_lt_succ _⟩ z) a
      ∂boardLaw m (n-k+j+1))=coefficient m (n-k+j) j d z) :
    ((n-k+(j+1):ℕ):ℂ)*A k m n z (j+1) d =
      ((n-k+(j+1):ℕ):ℂ)*F k m n z j d +
      ((d+1:ℕ):ℂ)*z*F k m n z (j+1) (d+1) := by
  have he := actual (hi.trans hm) (by omega : j ≤ n-k+j)
    (⟨0,Nat.zero_lt_succ _⟩ : Fin (n-k+j+1)) z d (stageTilt hi hm hn z hz)
  rw [project] at he
  exact he

end WastlundGhostColumnEdge

#print axioms WastlundGhostColumnEdge.actual
#print axioms WastlundGhostColumnEdge.stage
