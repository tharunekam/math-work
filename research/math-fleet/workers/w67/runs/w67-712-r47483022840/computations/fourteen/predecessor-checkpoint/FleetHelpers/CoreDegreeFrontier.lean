import FleetHelpers.DegreeCertificate

namespace FleetHelpers.CoreDegreeFrontier

open FleetHelpers.LinkCertificate FleetHelpers.DegreeCertificate FleetHelpers.DualCertificate

/- These are the lexicographic definitions used by LinkGeometry and
IncidenceDegree. The definitional equalities in DegreeFrontierBridge connect
their registered occurrence to this Std-only verification boundary. -/

/-- Increasing lexicographic order, with bit zero assigned to [0,1]. -/
def pairs (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (fun b => decide (a < b))).map (fun b => [a,b])

/-- Increasing lexicographic order, with bit zero assigned to [0,1,2]. -/
def triples (n : Nat) : List (List Nat) :=
  (List.range n).flatMap fun a =>
    ((List.range n).filter (fun b => decide (a < b))).flatMap fun b =>
      ((List.range n).filter (fun c => decide (b < c))).map (fun c => [a,b,c])

/-- For each present old triple, the three pairs forbidden from occurring
simultaneously in the new vertex's link. -/
def triangleClauses (n base : Nat) : List (List Nat) :=
  ((triples n).zipIdx.filter (fun p => base.testBit p.2)).map fun r =>
    ((pairs n).zipIdx.filter (fun p => p.1.all (fun i => decide (i ∈ r.1)))).map Prod.snd

/-- Dictionary positions whose natural-label edge contains the given vertex. -/
def star (dict : List (List Nat)) (u : Nat) : List Nat :=
  (List.range dict.length).filter fun i => decide (u ∈ dict[i]?.getD [])

def Legal (n base m : Nat) : Prop :=
  ∀ q ∈ triangleClauses n base,
    ∃ i ∈ q, i < (pairs n).length ∧ m.testBit i = false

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

end FleetHelpers.CoreDegreeFrontier
