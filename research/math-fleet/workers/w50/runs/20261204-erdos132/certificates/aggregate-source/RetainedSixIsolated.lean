module
public import RetainedSixClassification
public section
namespace Erdos132.Coverage.RetainedSixIsolated
theorem checked (i : Catalogue.Id) (lo : 5359 ≤ i.val) (hi : i.val ≤ 5469)
    (six : Catalogue.sites i = 6) (live : ReducedExcluded.excluded i = false) (t : TriangleJoin.Triple) :
    ProjectionFinish.Classified (ProjectionFinish.ambient (Catalogue.codes i) t) :=
  RetainedSixClassification.classify i lo hi six live t
end Erdos132.Coverage.RetainedSixIsolated
#print axioms Erdos132.Coverage.RetainedSixIsolated.checked
