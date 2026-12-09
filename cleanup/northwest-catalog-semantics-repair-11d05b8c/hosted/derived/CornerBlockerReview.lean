import CornerFiniteBlockerReview
import PatternBounds35Review
import PatternRepresentatives35Review

open OMA.S_oeis_a214294 Std.Sat
open Packing35.PatternNormalizationReview
namespace Packing35.CornerBlockerReview

def region : Tile := PhysicalSymmetryReview.corner false false

def nwHoles (F : Family) : Tile := region ∩ holes 35 F

theorem nw_inside (F : Family) : nwHoles F ⊆ region := Finset.inter_subset_left

def twoHolePatterns : List Tile :=
  [{(0,3),(3,2)}, {(2,3),(3,0)}, {(0,0),(0,2)}, {(0,0),(2,0)}]

theorem twoHole_card : ∀ S ∈ twoHolePatterns, S.card = 2 := by decide +kernel

noncomputable def tripleBlockers : CNF Cell :=
  ⟨((List.finRange 658).map fun i => negativeClause (pattern i)).toArray⟩

noncomputable def doubleBlockers : CNF Cell :=
  ⟨(twoHolePatterns.map fun S => exactClause region S).toArray⟩

theorem tripleBlockers_physical (F : Family) (three : (nwHoles F).card = 3)
    (missing : ∀ i : PatternIndex, nwHoles F ≠ pattern i) :
    tripleBlockers.eval (holeValue (nwHoles F)) = true := by
  simp only [tripleBlockers, CNF.eval, List.all_toArray, List.all_eq_true, List.mem_map]
  rintro c ⟨i, _, rfl⟩
  exact missing_equal_size (pattern i) (nwHoles F) ((pattern_card i).trans three.symm)
    (Ne.symm (missing i))

theorem doubleBlockers_physical (F : Family) (three : (nwHoles F).card = 3) :
    doubleBlockers.eval (holeValue (nwHoles F)) = true := by
  simp only [doubleBlockers, CNF.eval, List.all_toArray, List.all_eq_true, List.mem_map]
  rintro c ⟨S, hm, rfl⟩
  exact exactClause_three_vs_two region S (nwHoles F) (nw_inside F) (twoHole_card S hm) three

theorem c3333_nw_card (F : Family)
    (budget : PhysicalSymmetryReview.budgets F = (3,3,3,3)) : (nwHoles F).card = 3 := by
  have first := congrArg (fun x : ℕ × ℕ × ℕ × ℕ => x.1) budget
  exact first

#print axioms nw_inside
#print axioms twoHole_card
#print axioms tripleBlockers_physical
#print axioms doubleBlockers_physical
#print axioms c3333_nw_card
end Packing35.CornerBlockerReview
