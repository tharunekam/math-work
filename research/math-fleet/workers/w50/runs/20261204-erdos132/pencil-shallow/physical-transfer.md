# Physical upper-rank transfer

The source PencilShallowExposure.lean imports PencilExposedSites, RobustPencilEdges and ExposedPeelVertex. All supporting modules and the exact status of the stronger incidence experiment are pinned in commit 3569afcd39078aef29c4203a16cdda369af4012c. The aggregate workflow copies the raw canonical statement and rank reductions from upstream b9bcc91ae5fd823fa51c556de2cdbf2349180bda and checks this terminal file directly.

- shallow_of_centre_excess takes a pointwise bound on the actual two numerical upper-ranked distance rows touching the exceptional centres. It returns the corresponding lower obstruction for every exposed site.
- shallow_exposed supplies the complete quadratic-error inequality by the unconditional geometric two-circle incidence bound.
- shallow_vertex_dichotomy handles every finite retained set, including those with at most two points, and the alternative with fewer than R+2 total lengths. Its only geometric hypothesis is the canonical vertex test in that retained set.
- The sharper linear-in-deletions error still uses the conventional sampling argument in pencil-deletion/upper-rank-centre-incidences.md. A fully bound Lean proof of that stronger premise remains outstanding.

All terminal declarations in this directory are stock source candidates until a clean direct compiler log is attached. The separate 4,096-label calculation and previous arithmetic acceptance are distinct receipts.
