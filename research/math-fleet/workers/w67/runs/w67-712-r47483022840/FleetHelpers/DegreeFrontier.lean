import FleetHelpers.DegreeCertificate
import FleetHelpers.IncidenceDegree

namespace FleetHelpers.DegreeFrontier

open FleetHelpers.LinkCertificate FleetHelpers.LinkGeometry FleetHelpers.IncidenceDegree
open FleetHelpers.DegreeCertificate FleetHelpers.DualCertificate

/-- The necessary degree cuts for an extremal one-vertex deletion from an
old labeled triple mask to a new vertex with exactly `want` incident edges. -/
def minimumCuts (n old want : Nat) : List DegreeCut :=
  (List.range n).map fun u =>
    ⟨star (pairs n) u,
      want - degreeCount (triples n).length old (star (triples n) u)⟩

def MeetsMinimum (n old want link : Nat) : Prop :=
  ∀ u : Fin n, want - degreeCount (triples n).length old (star (triples n) u.val) ≤
    degreeCount (pairs n).length link (star (pairs n) u.val)

/-- Turn a terminal LP refutation into a certified obstruction for the
canonical pair/triple dictionaries. The table identities bind every row. -/
theorem blocks (c : LinkCase) (cuts : List DegreeCut) (n old want : Nat)
    (size : c.size = (pairs n).length) (budget : c.budget + want = c.size)
    (old_clauses : c.clauses = triangleClauses n old) (empty : c.listed = [])
    (shape : cuts = minimumCuts n old want) (reject : ∀ x, Holds (input c cuts) x → False)
    (m : Nat) (count : (present (pairs n).length m).length = want)
    (legal : Legal n old m) (degrees : MeetsMinimum n old want m) : False := by
  have deg : ∀ d ∈ cuts, d.minimum ≤ degreeCount c.size m d.star := by
    rw [shape,size]
    intro d hd
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hd
    exact degrees ⟨u,List.mem_range.mp hu⟩
  obtain ⟨a,ha,_⟩ := DegreeCertificate.forced_link c cuts m reject
    (by simpa only [size,count] using budget)
    (by simp [empty])
    (by rw [old_clauses,size]; exact legal) deg
  rw [empty] at ha
  exact List.not_mem_nil ha

end FleetHelpers.DegreeFrontier
