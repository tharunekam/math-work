# Two-small-set sparse core and a red-clique exterior obstruction

Independent W16 cleanup, generation 11. The preceding BoundaryMesoscopicMixing.md gives a one-sided codegree variance estimate; BoundaryCliqueDRC.md constructs genuine blue cliques of sublinear size with large holes. Here we use the full degree lower bound in the good core and the zero-sum projection onto a second small set. This proves **absolute**, not relative, mixing at two linear-in-p set sizes. We also obtain an exact red-clique exterior inequality that applies directly to ordinary Ramsey avoiders, not only the arbitrary-pin model. The primary W16 branch remains unchanged.

## 1. Exact incidence projection for any selected set

Let H be a finite simple red graph on g>=1 vertices, and S a nonempty set of size s. Suppose the degrees of vertices of S are between a and D, with 0<=a<=D, and each distinct pair in S has red codegree <=tau (no restriction on pairs outside S). For w in the ambient graph put x_w=|N_R(w) intersect S|, and C=sum_w x_w. Then

    sa <= C <= sD,
    sum_w x_w^2 = C + sum_{u,v in S, u!=v} codeg_R(u,v)
                 <= sD + tau s(s-1).

These count actual directed incidences and ordered pairs. Consequently the centered sum of squares obeys

    V=sum_w (x_w-C/g)^2
      <= sD + tau s(s-1) - (sa)^2/g.                       (1)

Let U be ANY nonempty subset of size b, overlapping S if desired, and E=sum_{w in U} x_w. The centered vector z_w=x_w-C/g has sum zero, so E-bC/g is its inner product with 1_U-b/g. The latter vector has squared norm b(g-b)/g. By Cauchy–Schwarz,

    (E-bC/g)^2 <= b(g-b)/g * V.                            (2)

This also holds for U equal to the entire graph; both sides are zero. Since C<=sD, the positive excess over bsD/g is no larger than the absolute centered deviation. Combining (1) and (2), dividing by (sb)^2, and dropping the favorable factors 1-b/g and -tau gives

    E/(sb) <= D/g + sqrt(D/(sb)+Delta_+/b),                 (3)
    Delta_+ = max(0,tau-a^2/g).

All displayed bounds apply to arbitrary sets S,U, including overlapping sets. If the degree and codegree hypotheses hold on the whole ambient graph, interchanging S,U in (3) improves the denominator of Delta_+ to max(s,b). This is an exact finite projection from the prior subset variance identity, not a probabilistic graph model.

## 2. Consequence at polarization equality: two p-sized sets and sublinear red cliques

Use the good majority set G in BoundaryUniformDegrees.md and BoundaryCliqueThinning.md, at N(log p)^2/p^3 -> c>0, L/p -> lambda, lambda+4c=1. There are g~c p^3/(log p)^2 good vertices; the uniform degree assertion there (all but O(p log p) exceptions) gives a~D~2c p^2/log p after restriction to G, since removing O(p log p) vertices changes each degree by o(p^2/log p). Every distinct good pair has internal red codegree at most tau=p-L+2p/log p~4cp. In particular a^2/g~tau, Delta_+=o(p), and D=O(p^2/log p).

Apply (3) to S,U subsets of G of sizes s,b>=delta p for any fixed delta>0. Uniformly in both sets,

    e_R(S,U)/(s b)
       <= D/g + sqrt(D/(s b)+Delta_+/max(s,b)) = o(1).      (4)

Here e_R counts ordered incidences (and counts both directions inside an overlap). This is a genuinely two-small-set statement. It does NOT give relative accuracy compared with the vanishing global density 2 log p/p; the o(1) error can be much larger.

For a red clique S of size s in G, put U=S in (3); its incidence density is 1-1/s. If D/g<=1/4 and s>=4, then (1-1/s)-D/g>=1/2. It follows that s^2/4<=D+s Delta_+, hence

    s <= 2 Delta_+ + 2 sqrt(Delta_+^2+D)
      <= 4 Delta_+ + 2 sqrt(D).                            (5)

The small cases can be included by taking the maximum with 3. For any disjoint red complete bipartite pair of equal side size s>=4, the same bound follows with density 1. Thus every red clique and every balanced red complete bipartite pair in the good core has order (respectively side size) o(p). This conclusion is stronger than merely excluding a red p-clique using the original arbitrary-pin cap, and is uniform even when lambda=0. It neither bounds cliques containing many exceptional vertices nor proves that the blue clique number reaches p.

## 3. Genuine Ramsey avoiders: exact exterior obstruction for any red clique

Let S be a red clique of size m>=2 in any finite simple graph of order n>=m. Assume only that the degrees of its vertices are between a and D, and that every red edge has codegree <=T. Within S each pair has exactly m-2 common red neighbors. Consequently T>=m-2. Write X=sum_{w outside S}|N_R(w) intersect S| and Y=sum_{w outside S} x_w(x_w-1). Then

    m max(0,a-m+1) <= X <= m(D-m+1),
    Y <= m(m-1)(T-m+2).

The latter is exact ordered-pair counting of exterior common neighbors. Cauchy–Schwarz gives X^2 <= (n-m)(X+Y), including the empty exterior when n=m. Using the lower and upper bounds on X and Y and dividing by positive m proves

    m max(0,a-m+1)^2
      <= (n-m)[D-m+1+(m-1)(T-m+2)].                        (6)

No bound on the codegrees of nonedges is used. In a genuine red-K_r/blue-K_q avoider (r>=3,q>=2), take

    a=max(0,n-R(r,q-1)),
    D=R(r-1,q)-1,
    T=R(r-2,q)-1.

These follow from the red neighborhood of a vertex, the blue neighborhood of a vertex, and the red common neighborhood of an actual red edge, respectively. Thus (6) is an unconditional finite inequality involving actual Ramsey numbers whenever a red m-clique is present. In a maximum-order avoider such cliques of size r-1 are supplied by the previously checked critical cloning/coverage lemmas (for a nonempty graph and r>=3). This implication does not use the arbitrary-pin hypotheses. Its diagonal exponential-scale specialization has not yielded a useful separated-scale estimate: the D term can be far larger than m^2. The two exact parent obligations remain open.

## 4. Reproducible evidence

check_sparse_core.js tests the exact integer versions of (1), (2), the positive-excess step preceding (3), and (6) on all 33,867 labeled graphs of orders one through six. Every nonempty S is tested. Every nonempty second set U is tested through order five; for order six test S, its nonempty complement, and every singleton, deduplicated. The replay allows pair caps and degree bounds specific to S, and tests exterior identities for every red clique. The finite checks are diagnostics, not a proof of the unbounded theorem. SparseCoreAlgebra.lean contains two abstract scalar transfers for pinned native verification, not the full graph proof or the asymptotic claims. No local pinned Lean or independent parallel subagent was available. No official stock submission is warranted.
