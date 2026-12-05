module
public import KeptSix5359To5376Interval
public import KeptSix5377To5395Interval
public import KeptSix5396To5414Interval
public import KeptSix5415To5433Interval
public import KeptSix5434To5451Interval
public import KeptSix5452To5469Interval
public section
namespace Erdos132.Coverage.RetainedSixClassification
open Erdos132.Coverage.Catalogue
theorem classify (i : Id) (lower : 5359 ≤ i.val) (upper : i.val ≤ 5469)
    (six : sites i = 6) (live : ReducedExcluded.excluded i = false) (t : TriangleJoin.Triple) :
    ProjectionFinish.Classified (ProjectionFinish.ambient (codes i) t) := by
  by_cases edge5376 : i.val ≤ 5376
  · exact KeptSix5359To5376.classify i (by omega) edge5376 six live t
  by_cases edge5395 : i.val ≤ 5395
  · exact KeptSix5377To5395.classify i (by omega) edge5395 six live t
  by_cases edge5414 : i.val ≤ 5414
  · exact KeptSix5396To5414.classify i (by omega) edge5414 six live t
  by_cases edge5433 : i.val ≤ 5433
  · exact KeptSix5415To5433.classify i (by omega) edge5433 six live t
  by_cases edge5451 : i.val ≤ 5451
  · exact KeptSix5434To5451.classify i (by omega) edge5451 six live t
  exact KeptSix5452To5469.classify i (by omega) upper six live t
end Erdos132.Coverage.RetainedSixClassification
#print axioms Erdos132.Coverage.RetainedSixClassification.classify
