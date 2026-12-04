# Graph anchor-capacity wrapper

Status at handoff: complete proof draft, awaiting pinned-toolchain compilation
and the independent `AnchorGraphAxiomGuard.lean` audit. It contains no proof
placeholders or custom axioms.

The supports are exactly `T.filter (fun i => G.Adj b i)`. The verified
`not_cycleFour_contained_iff` bridge supplies common-neighbor uniqueness from
Mathlib's actual condition `¬ (SimpleGraph.cycleGraph 4).IsContained G`.
Distinct vertices therefore have supports whose intersection has at most one
point, so `C4AnchorCapacity.lean` applies.

The public conclusion is `B.card ≤ T.card` whenever every vertex in `B` has
at least `r ≥ 2` neighbors in `T` and `T.card < r ^ 2`. The ambient vertex type
may be infinite. The finite sets `B` and `T` may overlap and neither is
assumed independent; no maximum-set, domination, or regularity hypothesis is
used. The separate guard also checks the full statement with the explicit
adjacency filter, independently of the named support definition.

This is a graph form of the square-threshold exchange obstruction. It does
not establish the fixed exponent saving in the root Erdős 159 conjecture.
