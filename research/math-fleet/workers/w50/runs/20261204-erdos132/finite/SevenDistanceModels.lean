import TriangularModels

namespace Erdos132.TriangularModels

/-! Models from Amit and Claude, The Largest Planar Seven-Distance Sets,
version 2 dated 4 December 2026, Theorems 1 and 16.
The classification itself is not asserted or assumed in these Lean lemmas.
Only exact integer multiplicities of the stated models are checked. -/

def E1 : List Point := hexagram ++ [(-2,0),(-2,2),(0,-2)]
def E2 : List Point := hexagram ++ [(-2,0),(0,2),(2,-2)]
def F15 : List Point :=
  ((hexagram.erase (-1,-1)).erase (-2,1)) ++ [(2,0),(0,2),(-2,2),(2,1)]

theorem E1_counts :
    E1.Nodup ∧ E1.length=16 ∧
    counts E1 [1,3,4,7,9,12,13]=[33,24,20,24,9,4,6] := by decide

theorem E2_counts :
    E2.Nodup ∧ E2.length=16 ∧
    counts E2 [1,3,4,7,9,12,13]=[33,24,18,24,9,6,6] := by decide

theorem F15_counts :
    F15.Nodup ∧ F15.length=15 ∧
    counts F15 [1,3,4,7,9,12,13]=[30,21,18,21,6,3,6] := by decide

/-- All single-site deletions of either sixteen-site model retain three rare
lengths and a frequent length with at least 27 pairs. -/
def deletionCheck (ps : List Point) : Bool :=
  ps.all fun p =>
    let ds := distances (ps.erase p)
    decide (27 ≤ ds.count 1 ∧ 0 < ds.count 9 ∧ ds.count 9 ≤ 15 ∧
      0 < ds.count 12 ∧ ds.count 12 ≤ 15 ∧
      0 < ds.count 13 ∧ ds.count 13 ≤ 15)

theorem E1_deletions : deletionCheck E1 = true := by decide
theorem E2_deletions : deletionCheck E2 = true := by decide

end Erdos132.TriangularModels

#print axioms Erdos132.TriangularModels.E1_counts
#print axioms Erdos132.TriangularModels.E2_counts
#print axioms Erdos132.TriangularModels.F15_counts
#print axioms Erdos132.TriangularModels.E1_deletions
#print axioms Erdos132.TriangularModels.E2_deletions
