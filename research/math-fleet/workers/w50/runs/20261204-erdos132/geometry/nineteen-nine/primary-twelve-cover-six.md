# Twelve primary endpoints after the fourteen-site exclusion

Assume nineteen planar sites determine at most nine positive distances and at most one distance occurs on at most nineteen unordered pairs. The completed conditional fourteen/eight theorem at 0ef1d968993c286d3cca95ea8d0d3365fb7d2af7 proves that every fourteen-site subset uses all nine distances.

Deleting a vertex cover of at most five vertices of any fixed-distance graph would leave at least fourteen sites missing that distance. Consequently every fixed-distance graph has vertex-cover number at least six.

## Independence of the prerequisites

The dependency review used the immutable snapshot 8d1c9e113dcccba32eb28972e6a66e0b21038a1a and the final completion commit. The inspected notes were fourteen-eight-core.md, sixteen-eight-core.md, ten-seven-excluded.md, eleven-seven-core.md, nine-seven-high-diameter.md, nine-seven-with-seven-core-excluded.md, four-color-six-exchange.md, collinear-six-eight-seven-nine.md, and the fourteen- and fifteen-site seven-circle cutoffs.

The twelve- and thirteen-endpoint enumerations used by the fourteen/eight reduction have eight available ranks. Their hypotheses come from the earlier eight-site six-distance, twelve-site seven-distance, circle, line, and smaller-core exclusions. The current primary twelve-endpoint search has nine ranks. None of the inspected prerequisites uses that search, the new global two-contact theorem, or its penultimate-edge frequency consequence. This review checks the dependency scope. The full exact catalogues and observer computations retain their separately recorded reproduction and Lean-transport obligations.

## Exact graph partition

The executable primary-twelve-cover-six.cjs reconstructs graphOrbits(12,9,11). It verifies all 786 orbits are forests. For 746 orbits it supplies an explicit vertex cover with at most five vertices. These orbits are excluded by the fourteen-site theorem.

Exactly forty orbits remain, with indices 746 through 785. Each has an explicit cover of size six and contains every opposite pair (i,i+6), for i from zero through five. Thus each contains an opposite perfect matching.

The earlier cover-at-least-five workload had 340 orbits. This implication removes all 300 cover-five orbits from that workload. Among the forty cover-six orbits, complete certificates close 747, 748, 752, 753, 755, 756, 760, 769, and 785. The remaining thirty-one rank trees continue on their durable checkpoints.

The certificate audit supports minimum covers four, five, and six, with respective universes of 671, 340, and forty orbits. Run node primary-twelve-certificate-audit.cjs . 6 for a full local receipt audit.

The graph partition is independent of the current search strategy. The root Lean theorem and the general certificate transports remain pending.
