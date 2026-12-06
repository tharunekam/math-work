# Exact pivot-template cap and adaptive zero-certificate locality barrier

Continuation of W163's translation-invariant templates (../README.md), switching-compatible sets and nonlinear lift obstructions. This is a structural obstruction, not another entropy-constant optimization, not a proof of the asymptotic root and not an external originality claim. The highest-differing-coordinate construction is classical stepping-up (e.g. Conlon–Fox–Sudakov, https://www.its.caltech.edu/~dconlon/GraphRamsey.pdf, section 2). The argument below concerns **even tetrahedron parity**, not the ordinary monochromatic cap. The exact ordered-coherence formula and adaptive locality application are the present internal deductions.

## 1. Exact cap of a pivot-pair template

Fix an ordered basis e_0,...,e_(m-1) of V=F_2^m, and write delta(x,y) for the largest index where distinct x,y differ. In a triple the three pair deltas have two equal larger values r and one smaller value q. Its affine direction has the two distinct echelon pivots q<r. Let G be any binary graph on the ordered index set, and set t(L)=G(q,r) for each two-plane with those pivots.

Call I an ordered coherent set of indices if for each q in I, the values G(q,r) for r in I with r>q are all equal (the condition is vacuous for zero or one successor). Let ell(G) be its maximum cardinality, with ell(empty)=0. Let K(t) be the largest vertex set with even parity on every tetrahedron.

**Exact theorem: K(t)=2^ell(G).** In particular every pivot-pair template in m dimensions has a compatible set of size strictly greater than m (also true for m=0).

Lower bound: choose a maximum coherent I. For q in I let f(q) be its common outgoing-to-larger sign, arbitrary for the largest q. In the coordinate cube U=span(e_i:i in I), give pair x,y the primitive f(delta(x,y)). Every triangle sum equals f(q), since the two equal larger terms cancel; by coherence f(q)=G(q,r). Thus t restricted to U is a graph coboundary. Every tetrahedron in U has even parity and |U|=2^ell(G).

Upper bound: form the compressed binary trie of an arbitrary nonempty compatible A by splitting at the largest differing coordinate of the vertices at each node. Each internal node has two nonempty children, with its splitting index strictly larger than every descendant splitting index. Leaves are exactly A. For any root-to-leaf path, and any three of its splitting indices q<r<p, choose two vertices a,b from opposite children of the q-node; choose c from the child of the r-node not containing that q-node; choose d from the child of the p-node not containing that r-node. These vertices are distinct and their pair deltas are delta(a,b)=q, delta(a,c)=delta(b,c)=r, delta(a,d)=delta(b,d)=delta(c,d)=p. The four template faces have signs G(q,r), G(q,p), G(r,p), G(r,p). Compatibility forces G(q,r)=G(q,p). This works for every triple of path labels, so all its splitting labels are coherent. Hence the binary trie has height at most ell(G), counting internal nodes on a longest path. A full binary tree of height h has at most 2^h leaves by induction, proving the upper bound. This also shows an optimal compatible set can always be taken to be a coordinate cube, even if there are noncube optimizers.

Elementary ordered focusing gives ell(G)>=floor(log2 m)+1 for m>=1. Indeed when there are n>=2 vertices select the smallest, retain the larger of its two sign classes among the n-1 larger vertices, and repeat. At least ceil((n-1)/2)=floor(n/2) remain. From n>=2^(d-1) this yields a coherent set of size d by induction; its outgoing signs need not be globally constant. Therefore K(t)>=2^(floor(log2 m)+1)>m. If no compatible k-set exists, necessarily m<=k-2, much stronger than the quadratic threshold. The argument does not use graph Ramsey numbers or a probabilistic bound.

## 2. Nonlinear, adaptive zero-certificate locality

For a two-plane with pivots j<i, use its unique echelon pair v,u: delta(0,v)=j, delta(0,u)=i and u has zero j-th coordinate. All other entries are tail coordinates; entries higher than their pivots are zero. A general template t can be an arbitrary Boolean function of those entries, separately for every pivot pair.

Let G(j,i)=t(span(e_j,e_i)). Assume only that for each j<i there is a set F_ij of tail **coordinate indices** (excluding i,j) such that if both echelon vectors have zero entries at indices in F_ij wherever those entries can vary, then t(L)=G(j,i). No restriction at all on t at other inputs. This zero-certificate hypothesis includes fixed local dependencies, and also a completely adaptive bit-query algorithm whose all-zero tail execution inspects at most D distinct indices: fixing the queried bits to zero forces exactly that same execution. Counting indices instead of individual bits only weakens the hypothesis. Certificates may be chosen independently by pivot pair, and arbitrary nonlinear or high-degree dependence elsewhere is allowed.

Build a 3-uniform dependency hypergraph on the m coordinates: put {i,j,h} in its edge set whenever h is in F_ij. If I is independent in this hypergraph, then for every two-plane in the coordinate subspace U_I, its pivots lie in I and its echelon vectors are supported on I. Since no F_ij meets I when i,j are in I, its zero certificate holds. The restriction of t to U_I is exactly a pivot-pair template on |I| ordered coordinates. By Section 1 it has a compatible set of size >|I|. This reduction uses only the zero certificates, not the full dependency graph of the Boolean functions.

Write E for the number of distinct dependency triples and q for the independence number. For any p in [0,1], randomly select each coordinate with probability p. Delete one vertex from each retained dependency triple, processing them in any order and skipping those already destroyed. The resulting independent set has expected size at least pm-p^3 E, so q>=pm-p^3 E. This is the usual probabilistic alteration argument, with the particular dependency encoding being the current application.

If |F_ij|<=D for every pair with D>=1 and m>=2, then E<=D m(m-1)/2. Choose p=sqrt(2/(3D(m-1)))<=1. It gives

    q >= (2/3)m sqrt(2/(3D(m-1)))
      >= sqrt(8m/(27D)).

If the old template has no compatible k-set then q<=k-2. Therefore

    m <= (27/8) D (k-2)^2.

For D=0 the exact pivot barrier m<=k-2 applies. The statement with E instead of D can be stronger for sparse certificates. Thus a successful sequence with m/k^2 unbounded cannot have uniformly bounded zero-certificate locality per pivot pair, even with unbounded polynomial degree elsewhere. In contrast to entropy estimates, this is a structural necessary condition on a single construction.

## 3. Shared per-pivot dependency bound

Suppose instead that for each i there is a fixed set F_i of at most D lower coordinate indices, and a zero certificate for pair j<i is contained in (F_i union F_j) minus {i,j}. Construct the graph of edges {i,h}, h in F_i. In increasing coordinate order each vertex has at most D earlier neighbors, so greedy proper coloring uses at most D+1 colors. A largest color class I has |I|>=m/(D+1) and contains no dependency triple. Apply Section 2, obtaining

    m <= (D+1)(k-2).

This includes bounded lookback windows and shared sparse coordinate masks, with arbitrary nonlinear tail behavior outside the certificates. To achieve unbounded m/k^2 within this architecture requires unbounded D/k. For both locality results one may optimize over the ordered basis, and over simultaneous Cayley gauges t -> t + delta_line f: the latter preserves every old compatible set since its tetrahedron parity is identically zero. No polynomial-degree assumption occurs.

## 4. Verification and next step

The executable audit constructs every binary graph on 1 through 4 ordered coordinates; it independently computes each exact compatible cap by direct tetrahedron parity and upward propagation of forbidden four-sets, and computes ell(G) by exhaustive coherent-index search. It checks the coordinate-cube witness, the strict focusing bound, and seeded arbitrary nonlinear pair-tail tables with both independent and shared dependency certificates. For each sampled dependency instance it computes the true independent-set optimum and directly checks echelon coefficient restrictions for all independent vector pairs of the selected coordinate cube.

Audit result: {"graphs":75,"subsets":4196388,"tetra":117042,"capChecks":75,"witnessChecks":75,"localityCases":180,"localityLines":14421,"dependencyChecks":3485}. Source commit d797eaf24ef66dd928f23765f78e254840520f53. Run node audit.js.

The Lean companion proves abstract parity and binary-tree helper facts only, pending pinned verification; the complete echelon and alteration theorem remains analytic. No stock root checker or upstream claim. The result rules out naive pivot stepping-up and a broad adaptive-locality modification even when high-degree perturbations destroy the earlier degree-based arguments. It does not rule out templates with dense, nonlocal zero certificates in every basis and gauge; those, or an independent dimension-raising construction, are the next meaningful possibilities.
