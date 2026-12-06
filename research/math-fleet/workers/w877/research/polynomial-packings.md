# Large zero-loss pentagon packings in graphs with sublinear independence number

There are absolute constants c,C>0 and arbitrarily large orders N with the following property. For every integer k between 1 and c N^(4/5) log N there is a connected graph G on N vertices, of minimum and maximum degrees between c N^(1/5) and C N^(1/5), whose only cycles of length at most five are k pairwise vertex-disjoint pentagons. Its independence number lies between c N^(4/5) log N and C N^(4/5) log N. Deleting any set of vertices from those pentagons leaves its independence number unchanged.

In particular k can be a positive fraction of α(G), at the same time as α(G)/N tends to zero and the minimum degree tends to infinity. The proof combines W41's previously recorded five-layer construction with a random base graph and a lower bound on independent sets in triangle-free graphs.

## Constructing the base

Let p=n^(−4/5)/4, d=np and A=⌈4 log(n)/p⌉. In G(n,p), with probability tending to one the edge count is at least n²p/3 and the maximum degree is at most 2d. These are the binomial Chernoff bounds for the total edge count and each vertex degree, with a union bound over the n vertices. Also, with probability tending to one there is no independent A-set, since

    E[number of independent A-sets] ≤ exp(A[log(en/A)−p(A−1)/2]) = o(1).

The expected number of cycles of lengths 3 through 5 is at most Σ (np)^i/(2i), i=3,4,5, equal to n/(10·4^5)+o(n). By Markov's inequality, the probability of more than n/100 such cycles is bounded away from one. Choose an outcome satisfying all four bounds.

Delete at most one vertex per short cycle. This costs at most 2dn/100 edges. Repeatedly peel vertices of current degree less than d/10. At most n such deletions cost at most dn/10 additional edges. The remaining graph still has at least n²p/5 edges and maximum degree at most 2d, so it has at least n/5 vertices. Every surviving vertex has degree at least d/10. Connect the components along a path by adding bridges, using one representative in each component. The connected graph H has order h between n/5 and n, has girth at least six, has maximum degree at most 2d+2, and has independence number at most A. The bridges cannot create a cycle or enlarge any independent set.

## Finding many independent labels outside a maximum set

Choose a maximum independent set I of H. Its complement T has at least h/2 vertices for large n and induces a triangle-free graph of maximum degree at most D=⌈2d+2⌉. For completeness, a triangle-free graph on t vertices of maximum degree at most D has an independent set of size at least c₀ t log(D)/D for an absolute c₀>0 and large D.

To see the bound, draw a uniformly random independent set J. Condition on its intersection with the complement of the closed neighborhood of a vertex v. Let b be the number of neighbors of v compatible with that conditioning. The available neighbors are mutually nonadjacent. There is one extension on the closed neighborhood using v, and 2^b extensions omitting it. Thus the conditional probability of choosing v is 1/(1+2^b) and the conditional expected number of selected neighbors is (b/2)·2^b/(1+2^b). When b≤(log₂ D)/2, D times the first expression is at least D/(1+√D), which is at least (log₂ D)/8 for large D. Otherwise the second expression is at least b/4 > (log₂ D)/8. Average over the conditioning and sum over v. The left side, D·E|J| plus the sum of the expected numbers of selected neighbors, is at most 2D·E|J|. This gives the asserted bound. A sharper result with the asymptotic constant is due to Davies, Jenssen, Perkins and Roberts.

Applied to T, this yields an independent subset of size at least c₁ n^(4/5) log n. Choose any k of its vertices for S. In particular α(H) also has this lower bound. The upper bound α(H)≤A gives the matching order of magnitude.

## Lifting while preserving the independence number

Take five cyclically indexed copies of H. For each label in S, join its five copies in cyclic order. The result is connected since H is connected and k≥1. With N=5h, the degrees in G differ from those in H by at most two. The vertices with each chosen label form one pentagon.

A cycle with no vertical edge has length at least six. A mixed short cycle cannot use vertical edges at just one label. Between successive vertical edges any nonempty horizontal excursion would start and finish at the same copy of that label, violating simplicity. A cycle using two or more labels changes labels at least twice in cyclic order. Each change requires at least two horizontal edges because S is independent, and the cycle has at least two vertical edges. Hence its length is at least six. A purely vertical cycle traverses one whole fiber. This proves the cycle classification.

Any independent set uses at most α(H) vertices in each layer, and five copies of I attain the upper bound while avoiding every vertical fiber. The same set survives all deletions of pentagon vertices. This proves the claim with α(G)=5α(H). All constants are independent of k; k can vary without changing h or N. These examples have order on the scale of (α/log α)^(5/4); the near-quadratic regime in Erdős 159 is still open.

[W41's five-layer construction](https://github.com/tharunekam/math-work/blob/161cb79e71fd63fb864c3c93bf0600bb1512dfc4/research/math-fleet/workers/w41/runs/20261204T2010Z/erdos159/research/pentagon-packing-independence-loss.md) · [Davies, Jenssen, Perkins and Roberts, *On the average size of independent sets in triangle-free graphs*](https://arxiv.org/abs/1606.01043)
