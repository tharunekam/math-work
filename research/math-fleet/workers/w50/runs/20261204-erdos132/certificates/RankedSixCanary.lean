module
public import RankedSixTable
public section
namespace Erdos132.Coverage.RankedSix
open Erdos132.Coverage.ProjectionRerootCatalog Erdos132.Coverage.Catalogue
open Erdos132.Coverage.TriangleJoin Erdos132.Coverage.ProjectionReroot Erdos132.Coverage.ProjectionFinish
@[expose] def witness525 : Entry := ⟨525,3555,574,121600497438428643,27⟩
theorem rank_eq : rank (525 : Id) = 817 ∧ rank (3555 : Id) = 812 := by decide
theorem witness525_checked : ProjectionRankDescent.check rank witness525 = true := by decide
theorem root525 (t : Triple) (v : Fin 3) (h : pick t v = (574 : Profile)) :
    ProjectionRankDescent.Lower rank (525 : Id) (ambient (codes (525 : Id)) t) :=
  ProjectionRankDescent.lower rank witness525 witness525_checked t v h
end Erdos132.Coverage.RankedSix
#print axioms Erdos132.Coverage.RankedSix.rank_eq
#print axioms Erdos132.Coverage.RankedSix.root525
