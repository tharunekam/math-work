# All equality cases in the sixth twelve-slot class

The sharp \(1/54\) bound in **Sharp-class-six.md** has one continuous family of extremizers up to weighted graph isomorphism. Use the following 16 types, with disjoint pairs adjacent.

| Type | 30 | 180 | 204 | 225 | 1217 | 1224 | 1546 | 1601 | 1608 | 1793 | 2070 | 2100 | 2322 | 2337 | 2352 | 2818 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| Mass in units of \(1/18\) | 1 | 1 | 2 | 2 | \(t\) | \(1-t\) | 2 | \(1-t\) | \(t\) | 2 | 1 | 1 | 1 | 1 | 1 | 1 |

Here \(0\le t\le 1\), zero-mass types may be removed, and \(t\) is identified with \(1-t\) by an explicit graph automorphism. For \(0<t\le1/2\), the sixteen neighborhoods are distinct and the smallest positive type weight is \(t/18\). Different parameters in this range therefore give nonisomorphic weighted quotients. At \(t=0\) the fourteen surviving types give the 18-vertex endpoint example up to a size-preserving isomorphism.

In the fixed labeling of the 23 original polytopes, strictly positive equality occurs at the barycenters of masks 3, 12, 96 and 144, and along the following two segments of each of masks 108 and 147:
\[
 \lambda_0=\lambda_1=1/3,\quad\lambda_2+\lambda_3=1/3;
 \qquad
 \lambda_2=\lambda_3=1/3,\quad\lambda_0+\lambda_1=1/3.
\]
The open segments have sixteen occupied types. Their endpoints have fourteen occupied types. The four segments are related by verified graph isomorphisms matching both endpoint capacity vectors. In particular every interior example is weighted-regular of degree \(1/3\), and all its type-level nonedges have a common neighbor. The sixteen-type graph has six landmark slots witnessing failure of \(\mathcal D_3\).

## Why the finite list is exhaustive

On a leaf of the authenticated upper certificate, write the physical weighting as \(\sum_i p_i u_i\), and let \(M_{ij}\) be its verified expected ordered-pair cost coefficient, including the factor \(1/2\). If the minimum cost equals \(1/54\), then
\[
  \frac1{54}\ \le\ \sum_{i,j}p_ip_j M_{ij}\ \le\ \frac1{54}.
\]
Consequently \(M_{ij}=1/54\) for every \(i,j\) with \(p_i p_j>0\). The checker rebuilds all 424 leaves and lists every subset of generators satisfying those equalities. None contains more than two generators. After identifying shared faces in barycentric coordinates within each source cell, the candidates consist of 80 points and 38 edges, with 65 maximal faces.

At 56 candidate points an explicit true half costs strictly less. Each of the remaining 24 labeled points either carries the 18-vertex equality weighting up to isomorphism on its positive support or lies on one of the displayed segments. For 30 open candidate edges, the certificate gives one feasible half at each endpoint and linearly interpolates them. The two endpoint costs and their mixed coefficient are at most \(1/54\), and at least one is strictly smaller. The three degree-two Bernstein weights are positive inside an open edge, proving strictness there. The eight other edges are the two halves of each of the four displayed segments. These exact tests treat zero coordinates and shared vertices explicitly.

## A lower bound throughout the segment

Write the representative unnormalized capacities as \(w_i(t)=a_i+b_it\) from the table, of total 18. A minimizing half may be chosen with one pivot \(p\) and the full capacities on a set \(S\) excluding \(p\). Its residual
\[
 r(t)=9-\sum_{i\in S}w_i(t)
\]
must satisfy \(0\le r(t)\le w_p(t)\). These inequalities cut the unit interval down to one rational closed interval, possibly empty or a single point. Its unordered edge cost on that domain is
\[
  \sum_{ij\in E,\;i,j\in S}w_i(t)w_j(t)
   + r(t)\sum_{i\in S\cap N(p)}w_i(t).
\]
A half with integral full-set total and no partial coordinate is covered by choosing an unused pivot with zero residual. For all **228,392 feasible full-set/pivot policies**, the program forms the integer quadratic obtained by subtracting six. There are 1,214 distinct pairs of domain and polynomial. Each is nonnegative at both rational endpoints and at every interior minimum of a strictly convex quadratic. Thus every real half costs at least \(6/18^2=1/54\) throughout the segment. The original certificate supplies the matching upper bound.

## The finite extremal graphs

At order \(n\), exact equality is arithmetically possible only for \(n=18k\): the induced edge count is an integer and \(54\mid n^2\). For each \(a=0,\ldots,\lfloor k/2\rfloor\), replace the sixteen labels by independent fibers of sizes
\[
 (k,k,2k,2k,a,k-a,2k,k-a,a,2k,k,k,k,k,k,k),
\]
using complete edges between disjoint types. These graphs have minimum half-edge count \(6k^2=n^2/54\), and they give exactly \(\lfloor k/2\rfloor+1\) isomorphism classes at that order. For \(0<a\le k/2\), vertices within a fiber have identical neighborhoods, while different fibers have different neighborhoods. The smallest fiber then has size \(a\). The endpoint \(a=0\) has at most fourteen nonempty fibers. This proves distinctness. Conversely, the integral capacities in the exhaustive real classification force \(k=n/18\) and \(a=kt\) integral. For even \(n\), the two-coordinate concavity argument equates the fractional and integral minimum. Thus the weighted classification applies to each finite extremal candidate.

This equality description also applies when the original graph is a spanning subgraph of a maximal class-six host. The certificate supplies **24 affine half policies**, each attaining cost six throughout the representative interval. The two endpoint tests and the midpoint test suffice to identify each quadratic as the constant six. Every one of the 44 edges between positive types in the interior is used by some policy. Both endpoint supports have 32 type edges, each likewise used. Interior positivity follows because each selected coordinate is affine, nonnegative at both endpoints, and positive at the midpoint. In the integer blow-up the policy occupancies are integral. The selected vertices can be permuted within their fibers to contain any prescribed physical edge whose two fiber occupancies are positive. Removing any edge therefore produces a half of strictly smaller cost. A spanning subgraph can attain equality only by containing every edge of its extremal host.

## Independence and fractional coloring

Each extremal graph has independence number \(n/3\), fractional chromatic number three, and ordinary chromatic number four. Among the 415 independent subsets of the sixteen types, every set has weight at most \(1/3\) at both endpoints and therefore throughout the segment. The neighborhoods have weight \(1/3\). At each interior parameter exactly twenty independent type sets attain that maximum: the sixteen neighborhoods and the four other type-index masks \(1093,2062,25096,37440\).

Give the independent neighborhood \(N(v)\) fractional-color coefficient \(3w_v\). Weighted regularity makes each vertex's total coverage one, and the coefficients sum to three. Conversely the vector \(3w\) has total weight three and satisfies every dual independent-set constraint. An explicit four-coloring applies to the full sixteen-type graph, which contains the four-chromatic endpoint support. **verify_class_six_fractional_coloring.py** checks the independent sets, endpoint bounds and coloring.

Run **python3 -S verify_class_six_equality.py** alongside the original input, the registered upper packet, and **class-six-equality.json**. The program recomputes the tight-face extraction, strict physical halves, all interval polynomials, graph isomorphisms, and every extremal type edge using exact arithmetic. **class-six-equality-replay.json** records the source digests and returned counts.
