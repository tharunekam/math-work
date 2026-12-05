import TriangularWordGeometry
import LatticeRareExamples

namespace Erdos132.TriangularWordPhysicalCounts

open Erdos132.TriangularWordModels (Model)
open Erdos132.TriangularWordCatalogue
open Erdos132.LatticeRareExamples (physical rareLabels)
open OMA.S_erdos_132 (rareDistances)

def sites (m : Model) : Finset EisensteinTernary.Site :=
  (m.points.map TriangularWordGeometry.reflect).toFinset

private def correct (m : Model) : Bool :=
  decide ((sites m).card=13 ∧ (rareLabels (sites m)).card=m.rare)

set_option maxRecDepth 32000
set_option maxHeartbeats 8000000

private theorem group00_counts : group00.all correct = true := by decide +kernel
private theorem group01_counts : group01.all correct = true := by decide +kernel
private theorem group02_counts : group02.all correct = true := by decide +kernel
private theorem group03_counts : group03.all correct = true := by decide +kernel
private theorem group04_counts : group04.all correct = true := by decide +kernel
private theorem group05_counts : group05.all correct = true := by decide +kernel
private theorem group06_counts : group06.all correct = true := by decide +kernel
private theorem group07_counts : group07.all correct = true := by decide +kernel
private theorem group08_counts : group08.all correct = true := by decide +kernel
private theorem group09_counts : group09.all correct = true := by decide +kernel
private theorem group10_counts : group10.all correct = true := by decide +kernel
private theorem group11_counts : group11.all correct = true := by decide +kernel
private theorem group12_counts : group12.all correct = true := by decide +kernel
private theorem group13_counts : group13.all correct = true := by decide +kernel
private theorem group14_counts : group14.all correct = true := by decide +kernel
private theorem group15_counts : group15.all correct = true := by decide +kernel
private theorem group16_counts : group16.all correct = true := by decide +kernel
private theorem group17_counts : group17.all correct = true := by decide +kernel
private theorem group18_counts : group18.all correct = true := by decide +kernel
private theorem group19_counts : group19.all correct = true := by decide +kernel
private theorem group20_counts : group20.all correct = true := by decide +kernel
private theorem group21_counts : group21.all correct = true := by decide +kernel
private theorem group22_counts : group22.all correct = true := by decide +kernel
private theorem group23_counts : group23.all correct = true := by decide +kernel
private theorem group24_counts : group24.all correct = true := by decide +kernel
private theorem group25_counts : group25.all correct = true := by decide +kernel
private theorem group26_counts : group26.all correct = true := by decide +kernel

theorem exact_counts (group : List Model) (hg : group∈groups) (m : Model) (hm : m∈group) :
    (physical (sites m)).card=13 ∧ (rareDistances (physical (sites m))).card=m.rare := by
  have check : group.all correct=true := by
    simp only [groups,List.mem_cons,List.not_mem_nil,or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact group00_counts
    · exact group01_counts
    · exact group02_counts
    · exact group03_counts
    · exact group04_counts
    · exact group05_counts
    · exact group06_counts
    · exact group07_counts
    · exact group08_counts
    · exact group09_counts
    · exact group10_counts
    · exact group11_counts
    · exact group12_counts
    · exact group13_counts
    · exact group14_counts
    · exact group15_counts
    · exact group16_counts
    · exact group17_counts
    · exact group18_counts
    · exact group19_counts
    · exact group20_counts
    · exact group21_counts
    · exact group22_counts
    · exact group23_counts
    · exact group24_counts
    · exact group25_counts
    · exact group26_counts
  have h : (sites m).card=13 ∧ (rareLabels (sites m)).card=m.rare :=
    of_decide_eq_true (List.all_eq_true.mp check m hm)
  exact ⟨by simpa only [physical,Finset.card_map] using h.1,
    (LatticeRareExamples.rare_card (sites m)).trans h.2⟩

end Erdos132.TriangularWordPhysicalCounts
#print axioms Erdos132.TriangularWordPhysicalCounts.exact_counts
