import FleetHelpers.CoreDegreeFrontier

namespace FleetHelpers.PairDegreeFrontier

open FleetHelpers.CoreDegreeFrontier FleetHelpers.DegreeCertificate
open FleetHelpers.LinkCertificate FleetHelpers.DualCertificate

def starUnion (dict : List (List Nat)) (u v : Nat) : List Nat :=
  star dict u ++ star dict v

/-- Each unordered pair of old vertices supplies a cut obtained by deleting
both old vertices and applying the extremal bound on the remaining vertices. -/
def pairCuts (n old total cap : Nat) : List DegreeCut :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (fun j => decide (i < j))).map fun j =>
      ⟨starUnion (pairs n) i j,
        total - cap - degreeCount (triples n).length old (starUnion (triples n) i j)⟩

def MeetsPairs (n old total cap m : Nat) : Prop :=
  ∀ i j : Fin n, i.val < j.val →
    total - cap - degreeCount (triples n).length old (starUnion (triples n) i.val j.val) ≤
      degreeCount (pairs n).length m (starUnion (pairs n) i.val j.val)

/-- A closed witness identifies the entire list of possible positive link masks.
The same statement handles a terminal family with an empty list. -/
theorem classify (c : LinkCase) (cuts : List DegreeCut) (n old want total cap : Nat)
    (size : c.size = (pairs n).length) (budget : c.budget + want = c.size)
    (old_clauses : c.clauses = triangleClauses n old)
    (shape : cuts = minimumCuts n old want ++ pairCuts n old total cap)
    (listed_sizes : ∀ a ∈ c.listed, (present (pairs n).length a).length = want)
    (reject : ∀ x, Holds (input c cuts) x → False)
    (m : Nat) (count : (present (pairs n).length m).length = want)
    (legal : Legal n old m) (degrees : MeetsMinimum n old want m)
    (both : MeetsPairs n old total cap m) :
    ∃ a ∈ c.listed, present (pairs n).length a = present (pairs n).length m := by
  have lower : ∀ d ∈ cuts, d.minimum ≤ degreeCount c.size m d.star := by
    rw [shape,size]
    intro d hd
    rcases List.mem_append.mp hd with one | two
    · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp one
      exact degrees ⟨u,List.mem_range.mp hu⟩
    · obtain ⟨u,hu,rest⟩ := List.mem_flatMap.mp two
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp rest
      obtain ⟨in_range,lt⟩ := List.mem_filter.mp hv
      exact both ⟨u,List.mem_range.mp hu⟩ ⟨v,List.mem_range.mp in_range⟩ (of_decide_eq_true lt)
  have result := DegreeCertificate.forced_link c cuts m reject
    (by simpa only [size,count] using budget)
    (by intro a ha; rw [size,count]; exact listed_sizes a ha)
    (by rw [old_clauses,size]; exact legal) lower
  simpa only [size] using result

end FleetHelpers.PairDegreeFrontier
