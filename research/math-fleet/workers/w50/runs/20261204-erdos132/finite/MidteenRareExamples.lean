import LatticeRareExamples
import RareSimilarity
import SevenDistanceModels

namespace Erdos132.MidteenRareExamples

open Finset Erdos132.EisensteinTernary Erdos132.LatticeRareExamples
open OMA.S_erdos_132 (rareDistances minRareCount)

def fourteen : Finset Site := ([(0,0), (1,0), (0,-1), (1,1), (-1,-1), (0,1), (-1,0), (1,-1), (2,1), (-1,-2), (1,2), (-2,-1), (-1,1), (2,0)] : List Site).toFinset

def fifteen : Finset Site := (TriangularModels.F15.map (fun p => (p.1,-p.2))).toFinset

def sixteen : Finset Site := (TriangularModels.E1.map (fun p => (p.1,-p.2))).toFinset

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

theorem labels_exact :
    (fourteen.card = 14 ∧ rareLabels fourteen = {9,12,13}) ∧
    (fifteen.card = 15 ∧ rareLabels fifteen = {9,12,13}) ∧
    (sixteen.card = 16 ∧ rareLabels sixteen = {9,12,13}) := by decide

private theorem geometric {S : Finset Site} {n : ℕ}
    (size : S.card = n) (values : rareLabels S = {9,12,13}) :
    (physical S).card = n ∧ (rareDistances (physical S)).card = 3 := by
  refine ⟨by simpa only [physical,card_map] using size,?_⟩
  rw [rare_card,values]
  decide

theorem exact_counts :
    ((physical fourteen).card=14 ∧ (rareDistances (physical fourteen)).card=3) ∧
    ((physical fifteen).card=15 ∧ (rareDistances (physical fifteen)).card=3) ∧
    ((physical sixteen).card=16 ∧ (rareDistances (physical sixteen)).card=3) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,⟨e,f⟩⟩ := labels_exact
  exact ⟨geometric a b,geometric c d,geometric e f⟩

private theorem upper {S : Finset Site} {n : ℕ} (h : (physical S).card=n ∧
    (rareDistances (physical S)).card=3) : minRareCount n ≤ 3 := by
  unfold minRareCount
  apply csInf_le
  · exact ⟨0,fun _ _ => Nat.zero_le _⟩
  · exact ⟨physical S,h.1,h.2⟩

theorem upper_bounds : minRareCount 14 ≤ 3 ∧ minRareCount 15 ≤ 3 ∧ minRareCount 16 ≤ 3 :=
  ⟨upper exact_counts.1, upper exact_counts.2.1, upper exact_counts.2.2⟩

end Erdos132.MidteenRareExamples
#print axioms Erdos132.MidteenRareExamples.labels_exact
#print axioms Erdos132.MidteenRareExamples.exact_counts
#print axioms Erdos132.MidteenRareExamples.upper_bounds
