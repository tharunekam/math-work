import FleetHelpers.CoreDegreeFrontier

namespace FleetHelpers.CoreDegreeFrontier

open FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate FleetHelpers.DualCertificate

/-- A checked refutation of every unlisted link gives exhaustive labeled
coverage for one maximum-deletion parent, including parents with surviving links. -/
theorem classifyListed (c : LinkCase) (cuts : List DegreeCut) (n old want : Nat)
    (size : c.size = (pairs n).length) (budget : c.budget + want = c.size)
    (old_clauses : c.clauses = triangleClauses n old)
    (shape : cuts = minimumCuts n old want)
    (listed_sizes : ∀ a ∈ c.listed, (present c.size a).length = want)
    (reject : ∀ x, Holds (input c cuts) x → False)
    (m : Nat) (count : (present (pairs n).length m).length = want)
    (legal : Legal n old m) (degrees : MeetsMinimum n old want m) :
    ∃ a ∈ c.listed, present (pairs n).length a = present (pairs n).length m := by
  have deg : ∀ d ∈ cuts, d.minimum ≤ degreeCount c.size m d.star := by
    rw [shape, size]
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    exact degrees ⟨u,List.mem_range.mp hu⟩
  have count' : (present c.size m).length = want := by
    simpa only [size] using count
  have result := DegreeCertificate.forced_link c cuts m reject
    (by simpa only [count'] using budget)
    (fun a ha => (listed_sizes a ha).trans count'.symm)
    (by rw [old_clauses,size]; exact legal) deg
  simpa only [size] using result

#print axioms classifyListed
end FleetHelpers.CoreDegreeFrontier
