# Review of the signed-packing argument

The registered reduction uses an ambient linear family, a list of distinct leaders, disjoint color classes, and an uncovered family. For the bound in `TradeTransversals.lean`, take the image of the leader map as the family carrying the weights.

- Each leader and each uncovered line belongs to the ambient family. Its pairwise intersection bound therefore restricts to their union.
- Each leader belongs to its own color class, and that class is disjoint from the uncovered family. Thus a leader cannot also be an uncovered line.
- Each uncovered line meets every leader. Injectivity of the leader map preserves its cardinality and transports the indexed coefficients, total mass, and pointwise balances to its image.
- In H2 the minimum-rank hypothesis applies directly. In H3 the uniform rank implies the same lower bound.
- The affine construction attains the incidence bound. Adding a separate point for each nonaxis slope makes the uncovered lines pairwise intersect while leaving every column balance zero. The example lies below the high-rank order cutoff.

The resulting inequalities restrict the possible packing. Neither branch's required improved coloring follows from those inequalities alone.

[High-rank reduction and its hypotheses](https://github.com/lefttosolve2/open-math-agents/blob/93387769d75516e9580b80fb4d895740c9f750b6/reductions/Erdos19.erdos_19.R1.H2.R1.H1.R1.lean#L6920)
