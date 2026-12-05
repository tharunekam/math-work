module
public import RetainedSixPublicClassification
public section
namespace Erdos132.Coverage.RetainedSixPublicIsolated

theorem classify (i : Catalogue.Id) (lo : 5359 ≤ i.val) (hi : i.val ≤ 5469)
    (six : Catalogue.sites i = 6) (live : ReducedExcluded.excluded i = false)
    (t : TriangleJoin.Triple) :
    ProjectionFinish.Classified (ProjectionFinish.ambient (Catalogue.codes i) t) :=
  RetainedSixPublicClassification.classify i lo hi six live t

end Erdos132.Coverage.RetainedSixPublicIsolated
#print axioms Erdos132.Coverage.RetainedSixPublicIsolated.classify
