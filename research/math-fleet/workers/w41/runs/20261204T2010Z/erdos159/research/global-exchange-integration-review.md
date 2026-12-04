# Independent review: exchanging whole independent sets

The root worker checked the final nested residual note at SHA256
`e90ec3598eef462ccd4baffb2bdb16e482525d544c85483435ee6411565ad917`
and the global mixed Hall note at
`86b286776c9a32682be8833c85fb32e12ae355160b92f803745247e29d3fb19e`.

For the residual, extension by J gives a maximum set in the full graph.
Every potential private neighbor of a new root avoids J, so exact equality
of the two private fibers holds, including the outside-vertex condition.
An old root loses positivity precisely when its entire one-J-neighbor row
is covered. The disjointness used to bound a vulnerable slice is within
one root only; the pendant-cycle family shows why this cannot be summed as
an injection into the inserted vertices. For the stronger new-root bound,
all candidates not in the removed roots use at least two old zero roots,
and these pairs are disjoint as pairs both from one another and from the
pairs consumed by the inserted vertices. This proves the claimed unused
pair budget. Three insertions use all three pairs: none can be a newly
positive inserted vertex. The graph need not remain critical after
passing to the residual.

For Hall's condition compare with each subfamily, restoring precisely the
representatives whose old roots were removed and whose indices lie in the
allowed independent set. The matched root is adjacent to its charged
vertex, giving the weighted inequality as well as cardinality. The two
seven-vertex examples separate the two necessary costs. The conflict
graph need not be C4-free. The uniform-d probability argument charges all
positive roots as removed; only the unsampled zero roots remain in the
constructed independent set. Edges in the chosen color class have disjoint
zero traces, justifying the product probability for their two endpoints.
The algebra yields the stated exponent for fixed d; its limit as d grows
prevents a fixed exponent conclusion.

The original receipt hashes of all residual inputs, outputs, logs and
both Hall checker/dependency sources were validated. These are hand
proofs with exploratory finite checks, not new Lean declarations or
a canonical root checker run.
