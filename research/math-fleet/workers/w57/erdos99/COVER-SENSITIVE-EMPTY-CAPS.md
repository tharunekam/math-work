# Cover-sensitive empty-cap exchange in a diameter completion

2026-12-10 UTC, w57 generation 3. Written mathematics, not a Lean receipt or independently reviewed. Uses actual fixed-cardinality global optimality, not local jamming. The cap exchange gives an obstruction to deleting a diameter cover that leaves long hull edges; unlike the support-function cubic budget it depends on the actual cardinality of that cover.

## Statement

Let A be an original n-point planar one-separated global optimizer, D its diameter, n>=2, and C any vertex cover of the original diameter graph. Let R=A minus C. Assume P=conv(R) has nonempty interior, and let L_1,...,L_m be its edge lengths (maximal straight sides, not a subdivided walk). Write x_+=max(x,0). Then

    sum_i (L_i^2-8D)_+^(3/2) <= 6 sqrt(3) D (|C|-1).          (1)

Consequently every side satisfies

    L_i^2 <= 8D + (6 sqrt(3) D (|C|-1))^(2/3).                 (2)

In particular if a minimum cover has size O(sqrt(D)), deleting it must leave a hull with all sides O(sqrt(D)). If it has size o(D), the remaining hull has maximum side o(D^(2/3)). For any cover, the sum of L_i^3 over sides L_i>=4 sqrt(D) is at most 12 sqrt(6) D (|C|-1).

The same estimates also hold for the original hull conv(A) in place of P, with C any cover. This is independent of unit-contact or triangle-free hypotheses. A violation yields an explicit type of strict same-cardinality competitor, not merely a different minimizer.

## 1. A compact diameter completion

There is a compact convex K containing A, of diameter D, maximal under inclusion among subsets of diameter at most D. To see this, fix a in A and restrict all sets to the closed radius-D disk about a. The closure of the union of an inclusion-chain of compact convex sets containing A is compact convex and has diameter at most D: any two points of the union belong to a common chain member, and closure preserves the distance bound. The maximal-element principle gives K. Any x with |x-z|<=D for all z in K belongs to K: otherwise conv(K union {x}) would be a strictly larger compact convex subset of diameter D containing A (diameter of the convex hull equals diameter of the set, by the triangle inequality for convex combinations). In particular, if there is a uniform positive gap between D and all these distances, x lies in int(K), by the same assertion for a sufficiently small open ball about x. No constant-width classification is used.

## 2. A forced open cap over any retained hull edge

Choose a side of P of length L with endpoints a,b. Use orthonormal coordinates in which a=(-L/2,0), b=(L/2,0), and P lies in the half-plane y<=0. For -L/2<s<L/2 put u=(s,0), and write u=(1-lambda)a+lambda b. For every z in K,

    |u-z|^2 = (1-lambda)|a-z|^2+lambda|b-z|^2
              -lambda(1-lambda)L^2
            <= D^2 -(L^2/4-s^2).

Let w(s)=L^2/4-s^2>0. Since L<=D, 0<w(s)<D^2. The elementary inequality sqrt(D^2-w)<=D-w/(2D) follows by squaring its nonnegative right side. For any 0<t<w(s)/(2D) we obtain

    |(s,t)-z| <= |u-z|+t <= D - w(s)/(2D)+t <D,

with a strictly positive gap uniform in z. Thus every such point is in int(K). Restrict further to t>1. All retained sites lie in y<=0, so all their distances to (s,t) exceed one. Define the open cap

    V_e={(s,t): -L/2<s<L/2, 1<t<(L^2/4-s^2)/(2D)}.

Every point of V_e is eligible for a replacement, and has strictly subdiametral distance to every point of K. The nearest point in P to (s,t) is uniquely (s,0), lying in the relative interior of this very side: for any (s',t') in P, t'<=0, the squared distance is (s'-s)^2+(t'-t)^2>=t^2 with equality only at (s,0). Therefore caps belonging to distinct sides are disjoint, even in a polygon with arbitrarily small exterior angles. This is why they can be counted simultaneously.

If L^2<=8D the cap is empty. Otherwise write b0=sqrt(L^2/4-2D)>0. Direct integration gives

    area(V_e)= integral from -b0 to b0 of (b0^2-s^2)/(2D) ds
             = 2 b0^3/(3D)
             = (L^2-8D)^(3/2)/(12D).

## 3. Exact fixed-cardinality comparison

Put V=union_e V_e. This is a bounded open subset of int(K), at distance strictly greater than one from every site of R. The retained set R has diameter strictly less than D because C covers every original diameter pair. Every finite one-separated subset of V is therefore compatible with R, and its distances to R and internally are strictly less than D (for each x in int(K), any y in K has |x-y|<D, since K is contained in the closed radius-D disk about y). If such a subset has at least |C| sites, the union has at least n sites and diameter strictly less than D. Select exactly n, and normalize the attained minimum separation if greater than one. This contradicts global optimality.

Average translated unit triangular lattices over a fundamental cell of area sqrt(3)/2. If area(V)>sqrt(3)(|C|-1)/2, the mean number of trial lattice points is greater than |C|-1, so some translate gives at least |C|. Thus area(V)<=sqrt(3)(|C|-1)/2. Substituting the disjoint cap area formula proves (1). Equivalently this uses the unused-area bound in UNUSED-AREA.md but with a diameter completion rather than the original hull, and explicit parabolic caps outside the retained hull.

Equation (2) follows by discarding the other nonnegative summands. For L>=4sqrt(D) we have L^2-8D>=L^2/2, giving L^3<=2sqrt(2)(L^2-8D)^(3/2); sum to obtain the asserted cubic estimate. For the version using conv(A), repeat the cap construction on that hull: it contains R and all its edge endpoints are in K, so the same proof applies. No assertion that an arbitrary completion has no original diameter pairs is needed.

## 4. What this buys and what remains open

If a proposed cover deletion leaves a hull side violating (2), it cannot occur in a true optimizer, even if all local deformations were jammed. The cap proof also gives a simultaneous test on many moderately long edges, not just the longest one. It does not establish that an arbitrary original triangle-free optimizer has a cover whose retained hull has such a side. A regular dense shell can have only short hull edges, so this condition alone does not exclude the near-unit nonunit matching, does not show arbitrary phase alignment, and does not prove the root. The proof uses ordinary Euclidean geometry, a compact maximality argument and finite lattice averaging; no new Lean checker acceptance is asserted.
