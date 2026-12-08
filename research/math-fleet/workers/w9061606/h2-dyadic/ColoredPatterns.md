# Complete gap patterns in every exponent interval

Let E be the marks of a consistent H2 code. For 1 ≤ α < β ≤ 2 join distinct marks x < y when (y−x)^α < x < (y−x)^β. An eventual positive lower bound on S(N)/N forces this graph to contain cliques of arbitrarily large finite sizes after deleting any finite initial segment. A counterexample therefore needs entire finite Sidon subrulers in every band, with the condition holding for every pair in the chosen subruler.

## Monochromatic labels

Give the marks any fixed coloring χ with q colors. The exponent-band proof in LowerMeanDensity.md applies to the labels d whose two actual endpoints b(d) and b(d)+d have the same color. Refine each width-G bin by color. For s marks of an annulus through U, Cauchy–Schwarz and the unique original gap labels give

\[
s^2\le q(\lfloor U/G\rfloor+1)(s+2D),
\]

where D counts d ≤ G with b(d) in the annulus and χ(b(d)) = χ(b(d)+d). Distinct annuli have disjoint labels. All subsequent estimates in LowerMeanDensity.md apply for this fixed color count, losing a factor q in the lower density. In particular, if S(N) ≥ λN eventually, the matching-color labels in each intrinsic band 1 < α < β < 2 have lower density at least λ² log(β/α)/(266752q). This statement takes the cutoff limit with q fixed.

## Why arbitrarily large cliques follow

Suppose the outer-band graph for (α,β) has clique sizes bounded by K above some threshold. Choose 1 < α′ < β′ < 2 strictly inside (α,β). For the dyadic interval [X,2X), X=2^j, let R be the ceiling of (2X)^(1/α′) and l be one plus the ceiling of (2X)^(1/β). Color each point first by the parity of j and then by the parity of its width-R bin number within that interval.

A smaller-band edge has length less than R=o(X), so it joins points in the same or consecutive dyadic intervals. Equal first colors put both endpoints in a single dyadic interval. Equal second colors put them in a single width-R bin.

Within one bin, repeatedly take the least uncovered mark z and cover [z,z+l). The chosen representatives have pairwise gaps d ≥ l. Their lower marks are at most 2X, with d^β > 2X. For all sufficiently large X these gaps also satisfy d^α ≤ R^α < X, since α < α′. The representatives therefore form an outer-band clique and there are at most K covering intervals in the bin. Give each point its covering-interval index as the third color. Equal three-part colors in one bin force a gap less than l < X^(1/β′), excluding a smaller-band edge.

This uses at most 4K colors on the late marks. The finitely many initial exceptions may receive additional colors. The positive lower density of monochromatic labels in the smaller band contradicts the proper coloring. Unbounded clique sizes follow on every tail.

ColoredGaps.lean checks the finite colored-cell inequality. The density transfer and clique extraction above are paper arguments. Unbounded complete patterns alone leave open the general case.
