# A second test on the triangular input's leading coefficient

The two-block reduction H2 imposes a square condition on the input itself in addition to the rational output/input slope tested in RATIONAL_SLOPES.md. This rejects a further 249 increment ratios among the 3,043 cases with reduced denominator at most 100.

Let each inserted block have L≥1 digits and let q=10ᴸ. The kth input has a fixed base length plus 2Lk digits, because the most significant digit stays positive. The input index is i+di·(qᵏ−1)/(q−1), hence

    lim m(k)/q^(2k) = di²/(2(q−1)²).

Normalize these growing inputs at any fixed position in their eventual leading word: the normalization differs from division by q^(2k) by a fixed integral power of ten. Thus for the numerical value x of that infinite leading word, with its decimal point chosen immediately after a fixed prefix, 2x times an integral power of ten must be a rational square. Equivalently, at least one of 2x and 20x is a rational square. This conclusion is independent of where the point is placed because two successive factors of ten form a square. For the registered construction the first inserted block seen from the most significant end repeats indefinitely in the leading limit, producing an eventually periodic ray in the rational-slope graph.

For each surviving slope P/Q build the graph of RATIONAL_SLOPES.md again by an independent traversal. Repeatedly remove vertices with no remaining outgoing edge. What remains is precisely the reachable states having some infinite continuation. Explore from each remaining initial digit up to the first repeated state on a path. If any vertex of that cycle has more than one live outgoing edge, the slope is left unresolved: going around the cycle arbitrarily many times before taking the alternative edge gives infinitely many distinct rays. Different outgoing edges emit different digits. Otherwise the cycle is deterministic and continues forever. If no such branching cycle is found over all paths, this walk has exhausted the entire set of infinite digit words. Each is a fixed prefix u followed by a fixed nonempty recurring block v. Its input value with decimal point after u equals u+v/(10^length(v)−1). Exact integer square roots test numerator and denominator in lowest terms for 2x and 20x. Each computed ray is also checked by evaluating its actual limiting difference ratio.

Results for reduced 0<dj/di<1 and denominator at most 100 are:
* 954 fail the global maximum.
* 1,654 have no infinite digit ray.
* 249 have only finitely many rays; all 396 of these rays fail both square tests.
* 186 have infinitely many rays and remain unresolved by this test.

This eliminates 2,857 of 3,043 possible increment ratios from any H2 certificate. Through denominator 20 the 12 remaining ratios are 1/4, 1/6, 3/11, 4/11, 5/13, 1/14, 1/16, 4/17, 1/18, 2/19, 5/19, and 9/19. Ratios with multiple rays are not eliminated by the failure of any one selected witness. This is an obstruction to the registered construction, not to other proofs of A087597 infinitude.

Reproduce with `python endpoint_graph.py 100` beside ratio_graph.py. The output is in endpoint_census.txt.
