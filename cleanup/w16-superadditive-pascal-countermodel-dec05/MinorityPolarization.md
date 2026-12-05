# Minority degree classes consume the final pin budget

Independent continuation of BoundaryPinSharpOrder.md. This proves a structural constraint on the genuine graphs realizing its three **arbitrary-pin** caps, not on arbitrary Ramsey-critical graphs and not on the Ramsey limit.

## Finite polarization

Let N=M+L, partition the vertices into A and B with M>=L, where red degrees on A are at most (N-1)/2 and blue degrees on B are at most (N-1)/2. Such a partition exists after interchanging the color names (ties can be assigned to either class). Suppose the three pin caps of BoundaryPinSharpOrder hold, with integer p>=2.

For distinct u,v in A, their common red count is at most p: otherwise their common blue count is at least p by the four-pattern balance identity, violating the mixed cap. The complementary argument bounds common blue counts of distinct B vertices by p.

Write X,Y for the red and blue cross-edge counts, respectively, so X+Y=ML. If L=0 the minority claim is immediate. For positive L, ordered-pair double counting over the B-side red columns followed by Cauchy–Schwarz, and the complementary blue count over the A-side columns, give

    X^2 <= L (X+p M(M-1)),
    Y^2 <= M (Y+p L(L-1)).

Put u=X/(ML), v=Y/(ML). Then u+v=1 and

    u^2 <= 1/M + p/L,
    v^2 <= 1/L + p/M.

Since M>=L, both squares are at most (p+1)/L. Also u^2+v^2>=1/2. Consequently

    L <= 4(p+1).

This is a universal finite bound on the minority degree class, even if N is much larger than p. It improves on deriving only an average-degree bound. The proof uses graph consistency (a single shared cross-edge table), not separately feasible degree or codegree lists.

## Finite consumption of the majority codegree budget

Let d be the average red degree within A (edges to B excluded). The total ordered red pair incidences on A, counted over all possible witnesses, are at most p M(M-1). Witnesses in B already consume at least X^2/L-X, again by Cauchy–Schwarz. The sum of squared internal red degrees is thus at most Md+p M(M-1)-X^2/L+X. Its lower bound Md^2 yields the exact necessary inequality

    d^2 <= d + p(M-1) + L u - M L u^2.                 (1)

For M>2p+1, sample p pins uniformly from A and count vertices of A with no red edge to the pins, including the pins themselves if appropriate. Every counted vertex outside the pins is a common blue neighbor, so the count is at most 2p+1. As in BoundaryPinSharpOrder, Jensen and sampling without replacement imply

    d >= (M-p+1) [1-((2p+1)/M)^(1/p)].                (2)

No independence assumptions about the actual graph are required.

## Asymptotic tradeoff

Consider any sequence of admissible graphs with p tending to infinity and N (log p)^2/p^3 tending to c>0. Along any subsequence with L/p tending to lambda (such subsequences exist by the finite bound), M~N. If lambda>0 then v^2<=1/L+p/M tends to zero, hence u tends to one. If lambda=0 the cross-budget term L u^2/p tends to zero regardless of u. From (1), using 0<=d<=M-1 and L=O(p),

    limsup d^2/(Mp) <= 1-lambda.

In (2), log(M/(2p+1))=(2+o(1))log p, and log(M/(2p+1))/p tends to zero. Therefore

    liminf d^2/(Mp) >= 4c.

Combining gives the joint restriction

    lambda + 4c <= 1.

In particular, at a sequence achieving the existing upper asymptotic coefficient 1/4, the number of vertices in the opposite degree class must be o(p). Even at a smaller positive coefficient, each asymptotically positive fraction of p minority vertices consumes the same fraction of the majority's codegree budget. This is strictly more information than the order bound alone.

## Relation to the actual Ramsey obstruction

The corresponding true clique-pin condition only forbids a red (k-2)-clique and a blue (k-2)-clique in the respective common neighborhoods of the same pair; the pair's edge color would then create a forbidden k-clique. Common neighborhoods of arbitrary sets cannot be substituted for monochromatic clique witnesses. The numerical bound p in the argument cannot be inferred for Ramsey-critical graphs. For instance, using only R(k-2,k) to force the witnesses supplies a threshold of a different scale, and the above small-minority conclusion does not yield the separated-scale estimate. No value or convergence of Ramsey roots follows.

## Verification

Finite arithmetic and graph incidence identities were exhaustively replayed for every simple labelled graph of orders 2 through 6, using the exact maximum within-class relevant codegree as p (even when p<2). There were 29,844 graphs with both classes nonempty and 119,376 successful assertions. The script is included. This is a finite sanity check, not a proof of the asymptotic statement. PolarizationAlgebra.lean contains three scalar steps, pending pinned hosted compilation at initial commit. The earlier BoundaryPinAlgebra repair independently passed run 47534243467 (two axiom audits), as documented in boundary-algebra-receipt.json.
