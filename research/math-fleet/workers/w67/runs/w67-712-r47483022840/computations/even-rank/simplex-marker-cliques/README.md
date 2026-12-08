# A quadratic simplex bound for even rank congruent to two modulo six

Let r≥8 and r≡2 mod 6. The forbidden configuration is the complete r-uniform hypergraph on r+1 points. Write p for a limiting edge density of such families, q=1−p, u=r+1 and B=(r+3)(r+2)/2. Then

    r(r²−1)q² + [−r²+3r+3−4r/(r+2)]q − 3 ≥ 0.

At r=8 the admissible interval therefore satisfies

    p ≤ (1613−√21289)/1680 < 873269342294/10¹².

The argument uses finite-set incidence, two elementary moment inequalities and limits with fixed r. It applies to ordinary hypergraphs without reference to any signed orientation computation.

## Face excess and the cover condition

Given a u-set Q let i(Q) be its number of present r-faces, a(Q)=r−i(Q), and e=E[a]=r−up. A face with a≥2 is marked. Put m=P(a≥2) and s=P(a=1). Every Q has at least one missing r-subset. The number of its missing r-subsets is 1+a.

In a host of size r+3, take the complements of its missing r-edges. They form a family of triples. For a pair xy in the host the number of these triples containing xy is 1+a, where a is the excess of the u-face that omits xy. Consequently the sum over the B pairs of 1+a is divisible by three. Since B≡1 mod 3, the sum of a is 2 modulo 3. At a host vertex the sum of 1+a over its incident pairs is twice its triple degree. The number r+2 of incident pairs is even. Thus the sum of incident a is even. In a host without a marked u-face, the a=1 pairs form a simple graph with even degrees, and its edge count is 2 modulo 3. It cannot have two edges. Hence there are at least five singleton-excess pairs in such a host. If δ denotes the probability of an unmarked (r+3)-host, counting its singleton faces gives δ≤Bs/5.

## Overlap inequalities

Call a u-face clean if a≤1. Write x=1−m and let y be the probability that every u-face of a (u+1)-set is clean. All probabilities below are subsequential limits; retaining all local pattern densities requires only finitely many extra bounded sequences. Denote by D_k the ordered probability that two k-sets meeting in k−1 points respectively span a clean clique and fail to span one. For k=u,u+1, looking at their union shows

    D_u ≥ (x−y)/u,
    D_{u+1} ≥ 2(y−δ)/(u+1).

Indeed, add a new vertex to a clean k-set S. If the union is dirty it contains a dirty u-face with the new vertex. Removing any one of the k−u+1 old points outside that u-face retains the dirty face. These counts are exact at finite ground-set size. For the second overlap, averaging the extension density at the common u-core gives

    D_{u+1} ≤ y−y²/x.

For the first overlap let J be the probability that both u-sets are clean. Conditional on whether their common r-set is absent or present, the associated clean marginals are (x+s)/u and (rx−s)/u, respectively. The extra singleton term reflects its two missing subfaces. Conditional Jensen gives

    J ≥ (x+s)²/(u²q) + (rx−s)²/(u²p)
      = x² + (ex−s)²/(u²pq) ≥ Kx² − Dxs,

where K=1+e²/(u²pq) and D=2e/(u²pq). Here D_u=x−J. Both applications of Jensen can use independent choices of extensions with replacement. Resampling a coincident extension changes each probability by at most O_r(1/N), which vanishes in the fixed-r limit.

Assume x,y,p,q>0, as justified in the numerical interval below. The inequalities imply

    1−u+uKx−uDs ≤ y/x ≤ 1−2/(u+1)+2δ/[(u+1)y].

With C=2/[u(u+1)], c=1−(1−C)/K and λ=(D+CB/(5y))/K this gives

    m+λs ≥ c.

## Absorbing singleton faces

Write U=E[a(r+2−a)]. For 2≤a≤r its contribution is at least 2r, since a(r+2−a)−2r=(a−2)(r−a). A singleton contributes r+1. Thus U≥2rm+(r+1)s. Also U=2r+(r−3)E[i]−E[i(i−1)]. Jensen on extensions of an (r−1)-set gives E[i(i−1)]≥r(r+1)p² in the limit. In particular

    U ≤ V(p)=2r+(r−3)up−ru p².

We use p≤1−1/r. This standard bound also follows by the preceding mixed-extension argument for k=r with clean r-faces equal to the original present edges: each forbidden (r+1)-clique gives a missing edge when an extension is made, so p/r ≤ p(1−p) in the limit.

It suffices to work in the interval p=1−1/r−t with 0≤t≤2/r³. In it,

    V=2/r+(r+1)²t−r(r+1)t² < 4.54/r,
    m < 2.27/r²,   y ≥ 1−(r+2)m > .64.

In particular x>0. Also e=1/r+(r+1)t≤(1+2/r+2/r²)/r<4/(3r), p≥3/4 and q≥1/r. Hence D≤32/[9(r+1)²]<.044 and CB/(5y)<(11/9)/(5·.64)<.382. This proves λ<1/2. Therefore U≥2r(m+λs)≥2rc.

Since K=[r²−(r²−1)p]/(u²pq), substituting this lower bound into V(p) and cancelling positive factors gives the displayed quadratic G(q)≥0. At q=1/r,

    G(1/r)=−2(r−2)/[r(r+2)].

On q≥1/r its derivative is at least r²+3r+1−4r/(r+2)>r². Thus its unique positive root lies strictly between 1/r and 1/r+2/r³. All larger q already satisfy the result, which justifies the interval reduction.

## Comparison and computation

Eriksson's December 2026 preprint gives missing density at least 1/r+t_old where t_old=2(r−5)/[r(r+3)(r²+4r+6)]. In the quadratic above the new lower root is strictly larger for every r in this congruence class. Indeed, t_old<2/r³ and

    G(1/r+t_old) < −2(r−2)/[r(r+2)] + (r²+3r+3)t_old < 0.

The numerator of the final strict comparison, after cancelling positive factors, is 5r³+20r²+21r−6. The new additive term is 2/r³−14/r⁴+O(r⁻⁵), compared with 2/r³−24/r⁴+O(r⁻⁵) in that displayed bound. This comparison establishes no blanket publication-priority claim. See [the preprint](https://airr.science/papers/ARR-2026-4VWV24SCDF84AVKX/versions/v1/) and [Keevash's survey, §9](https://people.maths.ox.ac.uk/keevash/papers/turan-survey.pdf) for the earlier general clique-extension argument of de Caen.

Run `node verify.cjs` for integer root signs, the order-eight expansion and exhaustive low-degree checks on the parity obstruction. The finite numerical computation supplements the general counting argument.
