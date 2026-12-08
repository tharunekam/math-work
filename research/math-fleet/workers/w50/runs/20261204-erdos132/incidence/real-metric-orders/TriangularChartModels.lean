import LatticeRareExamples

namespace Erdos132.TriangularChartModels

open Erdos132.EisensteinTernary (Site)
open Erdos132.LatticeRareExamples
open OMA.S_erdos_132 (rareDistances pairMultiplicity)

set_option maxRecDepth 250000
set_option maxHeartbeats 0

-- The embedding uses the Eisenstein basis (1, omega). Reflect the second
-- axial coordinate in the data so the geometric norm is x^2+x*y+y^2.

def model17_00 : Finset Site :=
  ([(0,-1), (0,-2), (0,-3), (0,-4), (1,0), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (3,0), (3,-1), (3,-2), (4,0)] : List Site).toFinset

def model17_01 : Finset Site :=
  ([(0,-1), (0,-2), (0,-3), (0,-4), (1,0), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (3,0), (3,-1), (4,0), (4,-1)] : List Site).toFinset

def model17_02 : Finset Site :=
  ([(0,-1), (0,-2), (0,-3), (0,-4), (1,0), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (3,0), (3,-2), (4,0), (4,-1)] : List Site).toFinset

def model17_03 : Finset Site :=
  ([(0,-1), (0,-2), (0,-3), (0,-4), (1,0), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-3), (3,0), (3,-1), (3,-2), (4,0), (4,-1)] : List Site).toFinset

def model17_04 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (3,-3), (4,0)] : List Site).toFinset

def model17_05 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (3,-3), (4,-1)] : List Site).toFinset

def model17_06 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (4,0), (4,-2)] : List Site).toFinset

def model17_07 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (4,-1), (4,-2)] : List Site).toFinset

def model17_08 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-3), (4,0), (4,-1)] : List Site).toFinset

def model17_09 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-3), (4,0), (4,-2)] : List Site).toFinset

def model17_10 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-3), (4,-1), (4,-2)] : List Site).toFinset

def model17_11 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-2), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_12 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_13 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,-1), (3,-2), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_14 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (3,0), (3,-1), (3,-2), (3,-3), (4,-1), (4,-2)] : List Site).toFinset

def model17_15 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (3,0), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_16 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (3,-1), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_17 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-4), (3,0), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_18 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-4), (3,-1), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_19 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (3,-3), (4,0), (4,-1)] : List Site).toFinset

def model17_20 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (3,-3), (4,0), (4,-2)] : List Site).toFinset

def model17_21 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-3), (2,-4), (3,0), (3,-1), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_22 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-2), (2,-3), (3,0), (3,-1), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_23 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-2), (2,-4), (3,0), (3,-1), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_24 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,-1), (2,-2), (2,-3), (3,0), (3,-1), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model17_25 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,-1), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model18_00 : Finset Site :=
  ([(0,-1), (0,-2), (0,-3), (0,-4), (1,0), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (3,0), (3,-1), (3,-2), (4,0), (4,-1)] : List Site).toFinset

def model18_01 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (3,-3), (4,0), (4,-1)] : List Site).toFinset

def model18_02 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (3,-3), (4,0), (4,-2)] : List Site).toFinset

def model18_03 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model18_04 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def model19_00 : Finset Site :=
  ([(0,-2), (0,-3), (0,-4), (1,-1), (1,-2), (1,-3), (1,-4), (2,0), (2,-1), (2,-2), (2,-3), (2,-4), (3,0), (3,-1), (3,-2), (3,-3), (4,0), (4,-1), (4,-2)] : List Site).toFinset

def rareSquares : Finset ℕ := {9,12,13,16}

private def correct (p : ℕ × Finset Site) : Bool :=
  decide (p.2.card = p.1 ∧ rareLabels p.2 = rareSquares)

def page0 : List (ℕ × Finset Site) := [(17,model17_00), (17,model17_01), (17,model17_02), (17,model17_03)]
private theorem page0_correct : page0.all correct = true := by decide +kernel

def page1 : List (ℕ × Finset Site) := [(17,model17_04), (17,model17_05), (17,model17_06), (17,model17_07)]
private theorem page1_correct : page1.all correct = true := by decide +kernel

def page2 : List (ℕ × Finset Site) := [(17,model17_08), (17,model17_09), (17,model17_10), (17,model17_11)]
private theorem page2_correct : page2.all correct = true := by decide +kernel

def page3 : List (ℕ × Finset Site) := [(17,model17_12), (17,model17_13), (17,model17_14), (17,model17_15)]
private theorem page3_correct : page3.all correct = true := by decide +kernel

def page4 : List (ℕ × Finset Site) := [(17,model17_16), (17,model17_17), (17,model17_18), (17,model17_19)]
private theorem page4_correct : page4.all correct = true := by decide +kernel

def page5 : List (ℕ × Finset Site) := [(17,model17_20), (17,model17_21), (17,model17_22), (17,model17_23)]
private theorem page5_correct : page5.all correct = true := by decide +kernel

def page6 : List (ℕ × Finset Site) := [(17,model17_24), (17,model17_25), (18,model18_00), (18,model18_01)]
private theorem page6_correct : page6.all correct = true := by decide +kernel

def page7 : List (ℕ × Finset Site) := [(18,model18_02), (18,model18_03), (18,model18_04), (19,model19_00)]
private theorem page7_correct : page7.all correct = true := by decide +kernel

def catalogue : List (ℕ × Finset Site) := page0 ++ page1 ++ page2 ++ page3 ++ page4 ++ page5 ++ page6 ++ page7

theorem all_correct : catalogue.all correct = true := by
  simp [catalogue, page0_correct, page1_correct, page2_correct, page3_correct, page4_correct, page5_correct, page6_correct, page7_correct]

/-- The canonical rare lengths of each finite model are 3, sqrt 12, sqrt 13, 4. -/
open scoped Classical in
theorem canonical_rare (n : ℕ) (s : Finset Site) (hs : (n,s) ∈ catalogue) :
    (physical s).card = n ∧ rareDistances (physical s) = rareSquares.image lengthOf := by
  have h : s.card = n ∧ rareLabels s = rareSquares :=
    of_decide_eq_true (List.all_eq_true.mp all_correct (n,s) hs)
  exact ⟨by simpa only [physical, Finset.card_map] using h.1,
    (physical_rare s).trans (congrArg (fun t : Finset ℕ => t.image lengthOf) h.2)⟩

theorem exactly_four (n : ℕ) (s : Finset Site) (hs : (n,s) ∈ catalogue) :
    (rareDistances (physical s)).card = 4 := by
  have h : s.card = n ∧ rareLabels s = rareSquares :=
    of_decide_eq_true (List.all_eq_true.mp all_correct (n,s) hs)
  rw [rare_card, h.2]
  decide

def squaredSpectrum : List ℕ := [1,3,4,7,9,12,13,16]

theorem hexagon_multiplicities :
    (squaredSpectrum.map (fun k => pairMultiplicity (physical model19_00) (lengthOf k))) =
      [42,30,27,36,12,9,12,3] := by
  simp only [physical_frequency]
  decide +kernel

#print axioms canonical_rare
#print axioms exactly_four
#print axioms hexagon_multiplicities

end Erdos132.TriangularChartModels
