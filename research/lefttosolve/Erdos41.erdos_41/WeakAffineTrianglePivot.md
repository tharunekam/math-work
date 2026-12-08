# Weak B3 affine triangle rigidity and dense repeated-pair extraction (w48)

Written mathematical proof, not a pinned Lean verdict. This continues WeakSignedFibreMoment.md and OnlineTwinSquarefreeCollision.md. We isolate an exact graph mechanism for the C4 repeated-versus-repeated collisions; it is different from the fixed multiplier Schur estimate for genuine B3 sets in AffineIncidenceMultiplierTriangles.md. A weak row here means an integer Sidon set with injective squarefree triple sums (equivalently Sidon and B3-star). The arguments do not assume a bound on physical heights.

## 1. An exact affine-lift triangle theorem

Let P be a finite Sidon set of m integers and Q a finite weak set of n integers, not necessarily subsets of the same row. Fix any nonzero rational lambda. Put a simple graph G on P by joining a,b when lambda(a-b)=x-y for x,y in Q. For each oriented edge a->b its image (x,y) is unique by Sidon; reversing the orientation reverses the image. Distinct unordered edges have distinct unordered images, by Sidon of P and lambda nonzero.

For sign sigma=+1 or -1 and rational t define F(sigma,t)={a in P: sigma*lambda*a+t in Q}. Only the finitely many nonempty fibres matter. Let E be the number of edges, T the number of triangles, and R(Q) the number of unordered nontrivial equal length-three words, repetitions allowed, in Q. Then

    sum_(sigma,t) choose(|F(sigma,t)|,2) = 2E,
    T = sum_(sigma,t) choose(|F(sigma,t)|,3) + T_bad,
    0 <= T_bad <= 6 R(Q) <= 12 n^2.                         (1)

In particular if M=max(2,max |F(sigma,t)|), then T <= (2/3)(M-2)E+12n^2.

Proof. Every edge has one affine lift of each sign on its two endpoints, obtained by the unique ordered difference. For a triangle a,b,c, orient its edges cyclically. Its three image differences sum to zero. Let I,J be the multisets of positive and negative image endpoints. If I and J have a common member, cancel it: Sidon of Q gives I=J. If I=J, the three distinct directed edges without loops form a directed 3-cycle (a balanced directed graph on three edges has no 1-cycle, and a 2-cycle would leave a loop). The cycle has precisely three distinct vertices. Its orientation and the order of the three edge labels give either the map x -> lambda*x+t or x -> -lambda*x+t on the anchor triangle. Concretely, writing the image of a->b as x->y, the image of b->c must be y->z in the first case or z->x in the second. The respective maps send (a,b,c) to (x,y,z) and (y,x,z). The third edge fixes the remaining value. Both signs cannot work simultaneously: the unique image of a,b would have to be swapped, and the unique image of a,c would then require a common image of a equal to the image of both b and c under the first map. Thus each balanced (clean) triangle is counted exactly once by the affine fibres.

If I != J, their supports are disjoint, and at least one side has a repetition by the weak hypothesis. This is one of the nontrivial unordered triple equalities counted by R(Q). Fix such an equality, orient one multiset as positive, and pair its three occurrences with the three negative occurrences. There are at most 3! pairings. Reversing all pairs gives the same unordered anchor edges. Each pairing determines the unordered anchor edge set uniquely, by injectivity of unordered edge images, hence determines at most one triangle. This proves the exceptional bound.

For completeness, write R=C5+C4+C30+C3 in the multiplicity notation of WeakSignedFibreMoment.md. C5<=n(n-1), because the ordered repeated anchor and its singleton determine at most one squarefree triple. C4<=choose(n,2), because two repeated anchors determine the nonzero image difference and its two endpoints uniquely. C30<=n. For each 3a let k_a count type-(2,1) words at 3a. Then C3=sum k_a <= n+sum choose(k_a,2)<=n+C4, since 3a are distinct targets. Consequently R<=2n^2. These estimates require only the exact weak and Sidon conditions, not the previous weighted Fourier proof.

Every complete subgraph on r>=3 vertices all of whose triangles are clean lies in one affine fibre. Indeed choose a,b and compare the lifts of a,b,c and a,b,d. Their intercepts are determined by the ordered image of a,b. If their signs differ, write the first lift as f(x)=lambda*x+t (negate lambda if needed). The other lift is g(x)=-lambda*x+t+lambda*(a+b). The images of the edges a,c and a,d then have endpoint sets {f(a),f(c)} and {f(b),f(a+b-d)}. They cannot meet: distinctness rules out a=b,c=b,d=b and the remaining possibility a+b=c+d is excluded by Sidon of P. But a clean triangle a,c,d requires these images to meet, a contradiction. All third vertices therefore use the same sign and intercept. This proves the assertion for arbitrary r. The number of r-cliques not contained in a single affine fibre is at most 6R(Q)*choose(m-3,r-3), by assigning one exceptional triangle and completing it arbitrarily.

The graph bound is robust at critical comparable sizes. For any simple graph, 3T>=sum_v deg(v)^2-mE>=4E^2/m-mE: sum the common-neighbour lower bound deg(u)+deg(v)-m over edges. Thus if n=O(m), E>=(1/4+eta)m^2 for fixed eta>0, (1) forces M>=2eta*m-O_eta(1), i.e. one actual affine lift on a linear fraction of the anchors. If no such lift exists, the scaled-difference overlap graph has E<=m^2/4+o(m^2). This is about actual image witnesses, not merely difference magnitudes or continuum limits.

## 2. Cross-shell colour refinement

Partition Q into disjoint sets Q_j, and now keep only edges whose two image endpoints lie in the same Q_j, colouring by j. A rainbow triangle is impossible: its three image pairs have six distinct endpoints and give a forbidden squarefree equality. A clean triangle must be monochromatic, since its image edges form a cycle and share endpoints. A bichromatic triangle has exactly two edges of one colour i and the remaining edge of colour j != i. If the two i-edges had no shared endpoint, all six sites would be distinct. If they shared opposite-role endpoints in the cyclic orientation, cancellation and Sidon would make the triangle clean, impossible. Thus they share precisely one same-role endpoint a in Q_i, with the other two endpoints c,d in Q_i distinct (they cannot share both endpoints, as the edges are distinct). The j-edge is disjoint and gives b,e in Q_j. Up to reversing all orientations the resulting equality is exactly

    2a+b = c+d+e,   a,c,d in Q_i,   b,e in Q_j.

Conversely a fixed such C5 equality determines at most one bichromatic anchor triangle: the internal colour pairing fixes the unordered image pairs {a,c},{a,d},{b,e}, each with unique anchor preimage. Hence the number of bichromatic triangles with repeated colour i and single colour j is at most |Q_i|*|Q_j|, since each a,b specifies at most one squarefree triple. This is a sharper shell-local count than the unrestricted 6R bound.

For a genuine B3 target Q there are no exceptional triangles at all, regardless of the number or sizes of shells. In this case every triangle of the coloured graph is monochromatic and has a unique lift entirely in its colour class. If M bounds all these same-colour affine fibres, the same pair-count argument gives T <= (2/3)(max(2,M)-2)E. In particular a graph occupying more than 1/4+eta of the m^2 possible ordered scale of edges requires a single colour with a lift of size at least 2+2eta*m. This restriction also applies to infinitely many disjoint target shells: only finitely many edges are witnessed and the finite set of their endpoints suffices. No claim that the hypothetical bounded-cubic parent actually supplies that density of multiplied gaps is made.

## 3. Dense C4 collision extraction

Now take P=Q=A, a weak finite row of n sites, lambda=2. Restrict G to edges a,b whose image endpoints x,y are both different from a,b. These are exactly the C4 collisions 2a+y=2b+x, in bijection with unordered repeated-anchor pairs. Write E=C4(A). A triangle is still called clean or bad according to its image endpoints, and there are at most 6R(A) bad triangles.

For any pivot a, let B be its neighbour set in this restricted graph, d=|B|, and t_a the number of bad triangles containing a. On B put a link edge between b and each of the two image endpoints of a,b that lies in B. There are no loops because we used only four-distinct collisions. Orient each link from the neighbour b generating it (if generated twice choose either). Every induced subgraph on U has at most 2|U| edges; thus it is 4-degenerate and 5-colourable. In particular there is an independent H subset B of size >=d/5. More generally, for any nonnegative weights on B one can choose H retaining at least a fifth of their total.

Claim: C4(H)<=t_a. If b,c in H yield a surviving C4, then a,b,c form a triangle of the restricted original graph. If clean, the affine lift implies that the two image endpoints of b,c are one endpoint from the image of a,b and one from the image of a,c. Neither is in H, by independence of the links and b,c in H. This is incompatible with the C4 surviving in H. Hence every surviving C4 is a bad triangle incident to a, proving the claim.

For E>=delta*n^2 with delta>0, at least delta*n vertices have degree >=delta*n: the degree sum is >=2delta*n^2 and the remaining vertices each contribute less than delta*n. Since sum_a t_a <=18R(A)<=36n^2, one of these high-degree pivots has t_a<=36n/delta. Its independent H has

    |H| >= delta*n/5,
    C4(H) <= 36n/delta <= (180/delta^2)|H|,
    C3(H)+C4(H)+C30(H) <= (2+360/delta^2)|H|.                (2)

The last assertion uses C3<=|H|+C4 and C30<=|H| as before. Thus in the genuinely quadratic C4 regime, a linear-size weak subrow has linear total repeat-versus-repeat and all-equal-word collision cost. Only C5 (2+1 versus 1+1+1) can remain superlinear in this extracted subrow. This is not a graph independence assertion about G itself; the additional image links kill the clean triangles even when the neighbourhood is a large clique. For example the affine doubled-donor case has large clean cliques but is handled by this construction.

## 3a. A doubled affine chart actually gives a genuine B3 subrow

Suppose B is any finite or infinite subset of A with f(B) subset A for f(x)=2x+t or -2x+t. On B link x to f(x) if both belong to B and are distinct, and remove the at most one fixed point. This graph has maximum degree two. Greedy selection in the prescribed enumeration of the remaining vertices keeps at least one third of EVERY initial prefix: each accepted vertex can block at most two later vertices. The resulting H and f(H) are disjoint.

We claim that H is an ordinary B3 set, not just free of C4. First, a repeated-versus-repeated equality 2a+b=2c+d with distinct word multisets would give the pair equality f(a)+b=f(c)+d for positive slope, or f(c)+b=f(a)+d for negative slope. Disjointness of H and f(H) and Sidon of A force the corresponding entries equal. Likewise C3 (3a=2b+c) is a special case after writing 3a=2a+a.

It remains to eliminate C5 and C30. For positive slope, any C5 equality 2a+b=c+d+e with five distinct sites gives
    f(a)+b+c = f(c)+d+e.
The six sites in A are distinct because H and f(H) are disjoint, and f is injective. This contradicts B3-star. For negative slope the same original equality gives
    f(a)+c+d = f(e)+b+e,
again six distinct sites. For C30, 3a=b+c+d, use f(a)+a+b=f(b)+c+d in the positive-slope case, or f(a)+b+c=f(d)+a+d in the negative-slope case. Both are disjoint squarefree triple equalities. All possible nontrivial triple equalities in H have now been excluded (Sidon already excludes shared-site equalities and weak uniqueness excludes two squarefree words). No restriction on the intercept t is necessary.

Consequently a single fixed doubled affine chart inside an infinite weak parent, whose domain has positive lower cubic density, would yield a genuine infinite bounded-cubic B3 counterexample, with at most a constant-factor loss of density. In the finite regime, any triangle-rich C4 graph (T>=epsilon*n^3 for fixed epsilon>0) forces a chart on Omega_epsilon(n) sites by (1), hence a genuine B3 subrow on Omega_epsilon(n) sites. In particular C4>(1/4+eta)n^2 forces such a genuine subrow. The theorem is about a chart at a fixed intercept; moving charts of size proportional to the current prefix may be disjoint in successive geometric shells and do not imply a single bounded-cubic row. The dense-C4 pivot extraction (2) works below the triangle threshold as well, but yields only the stated linear cost for C4,C3,C30.


## 3b. Finite chart palettes can be combined at cubic price, with a compactness converse for moving covers

Let A be an increasing integer weak row. Suppose B subset A is covered by K fixed affine maps f_j(x)=sigma_j*2x+t_j, sigma_j in {+1,-1}, in the sense that for each x in B at least one f_j(x) belongs to A. Assign one such chart j(x) to each x. Remove the at most K fixed points of their maps. Form a simple graph on the remaining B by linking x to f_{j(x)}(x) if that image is also in B. Each site generates at most one outgoing edge and receives at most K (at most one per injective map). Greedy selection in the original order keeps H satisfying

    |H intersect A_m| >= (|B intersect A_m|-K)/(K+2)

for every prefix A_m; each chosen vertex blocks at most K+1 others. No selected vertex's assigned image belongs to H.

Set u_j=4^(j-1) for j=1,...,K and L=3*4^(K-1)+1. Define the increasing encoded row

    h(x)=L*x+u_{j(x)},    x in H.

We claim it is ordinary B3. An equality of encoded triple sums gives equality of the original triple sums and equality of tag multisets, because the absolute tag-sum difference is smaller than L and the base-four digits record the multiplicities 0 through 3. A nontrivial original equality is disjoint by Sidon, and at least one word has repetition by B3-star.

For an equality 2a+b=2c+d, tag multiset equality requires j(a)=j(c), since if the repeated-anchor tags were different, the other side could contain at most one copy of the first repeated tag. The shared chart map and disjointness of all assigned images from H yield a forbidden pair equality exactly as in Section 3a. The same reasoning covers 3a=2b+c after writing 3a=2a+a. For 2a+b=c+d+e at least two of c,d,e have the tag of a; use one of them as c in the positive-slope rewrite of Section 3a or as e in the negative-slope rewrite. Their assigned images have the same map and are distinct; the four original sites are distinct and none belongs to an assigned image. Thus there is a forbidden six-distinct equality in A. For 3a=b+c+d all four tags are the same, so the two rewrites from Section 3a apply as well. Two squarefree words cannot collide, and the all-equal versus all-equal case is trivial. This proves the claim.

Consequently if |B intersect A_m| >= alpha*m-C for all m and A has cubic rank height, then the encoded row has cubic rank height with a constant depending only on the old budget, K, alpha and C. Unlike choosing one of finitely many colour classes, this keeps a fixed fraction of EVERY sufficiently large prefix even when class densities oscillate.

There is a genuinely simultaneous finite-cover criterion. Suppose for arbitrarily large n there is a subset B_n of A_n and a cover by at most K doubled affine maps into A (maps may vary with n and images may lie outside A_n), such that |B_n intersect A_m| >= alpha*m-C for EVERY m<=n. Then a single B with the same prefix quotas and a cover by K fixed maps exists after discarding at most K sites. Proof: record the chart sign for each index j and a colour in {0,...,K} for every site, with 0 meaning unselected. Along an infinite subsequence of n stabilize the K signs and, by diagonal finite-alphabet compactness, the colours on each finite prefix. The quota passes to the limit. For each nonzero colour containing two distinct sites a,b, both eventually have that colour in the finite witnesses. Their image difference is the fixed nonzero sigma_j*2(a-b), which has at most one ordered representation in the entire A by Sidon. Thus their chart intercept is forced and the same in every sufficiently late witness. Every other site of that colour maps into A by eventual agreement on its finite prefix. Classes with at most one site account for at most K exceptions. Apply the preceding graph and tag construction to this limit cover. This handles nonnested chart covers, not just charts already fixed in advance. For a row of nonnegative integers, fixed negative-slope charts have finite domains; they are nevertheless harmless in the finite statement.

This criterion would suffice to turn a hypothetical weak parent into a genuine all-D counterexample. A cover of just a positive fraction of the FINAL prefix at each n, without the earlier quotas, does not satisfy it. The triangle bound and the pivot theorem above give no such simultaneous cover with uniformly bounded K. No all-D conclusion follows from a moving large chart alone.

## 4. Affine incidence transfers to weak targets

Let X,Y be arbitrary finite real sets of sizes u,v and let Q be any weak integer set, possibly infinite. For nonzero real coefficients alpha,beta and intercept gamma, join x,y if z=alpha*x+beta*y+gamma is in Q, using z as edge colour. The edge colouring is proper. In the proof of the earlier affine incidence theorem, count only length-three paths with all three edge labels distinct. Their signed value z1-z2+z3 equals the endpoint affine combination. By the exact weak signed-fibre theorem there are at most three proper unordered words at this value, each with two orders for the positive labels. For fixed endpoints, an ordered list of labels determines a unique path. There are therefore at most six such paths per endpoint pair.

If e>16 max(u,v), prune vertices with degree below e/(4u),e/(4v). At least e/2 edges remain and the minimum degrees on either side exceed four. For each middle edge, choose a first outer label different from the middle label and a second outer label different from both. Properness excludes at most one and two edges respectively. There are at least e^2/(64uv) choices per middle edge. Thus e^3/(128uv)<=6uv, proving

    e <= 16 max(u,v)   or   e^3 <= 768 (uv)^2.                (3)

For X,Y,Q subsets of weak rows of at most m points this gives e<=16m^(4/3), uniformly in all coefficients and without any size assumption on Q if only X,Y are bounded. In particular C3(A)=O(n^(4/3)) directly, independent of the previous quadratic collision bound.

The tolerant analogue also transfers: assume X,Y are subsets of integer weak rows, |alpha|,|beta|>=1, and allow a chosen z in Q within W of alpha*x+beta*y+gamma. In any interval of length 2W a weak row has at most L=2+ceil((36W+6)^(1/3)) sites by counting its injective squarefree triple sums (choose(k,3)>=(k-2)^3/6 for k>=3). Thus for any vertex and label at most L incident edges have that label. Use the same pruning if e>16L max(u,v), choosing outer labels different from the middle and each other. At most L and 2L choices are excluded, so the same lower path count applies. For each endpoint pair, signed label value lies within 3W of its affine combination, giving at most floor(6W)+1 integer values and six ordered proper label words each. The first and last labels each determine at most L choices for their adjacent interior vertex. Hence

    e <= 16L max(u,v)   or
    e^3 <= 768 (floor(6W)+1) L^2 (uv)^2.                    (4)

For u,v<=m this is o(m^2) at W=o(m^(6/5)), matching the exponent of the older genuine-B3 tolerant bound. This transfers an actual near-incidence avoidance input to weak parents without assuming repeated terms are collision-free. No claim about arbitrary correlated records spanning more than these paths follows.

## 5. Regression and remaining obligation

The companion exact integer JS regression is verify_weak_affine_pivot.js, immutable commit c7226e23e7d7e75150f201c10bc489e1b2f0acda. It enumerates all subsets of [0,11], random rows, positive and negative doubled positional donors, and a deliberately planted bad triangle. The latter uses independent positional anchors a,b,c and sites x,x-2(a-b),x-2(b-c),u,u-2(c-a). It exhibits a genuine nonbalanced image triangle whose equation is a repeated-versus-squarefree collision. All finite values are exactly representable integers or half-integers; no approximate comparisons. The checker verifies exact weak status, (1), common lifts on clean K4, and pivot extraction for every tested nonempty restricted neighbourhood. It checks (3) through direct distinct-label path enumeration. Result: 4615 rows, 906 Sidon, 881 weak, 14209 squarefree triples, 684 nontrivial triple equalities, 4405 scaled-difference graphs, 11716 edges, 14506 triangles (14470 clean, 36 bad), 14337 nontrivial affine fibres, 14878 clean K4 checks, 456 pivots and 589 retained sites across pivots, zero retained C4 in these small examples; 3524 affine incidence graphs, 1047 proper paths, 94348 endpoint pairs and 10661 incidence records. The general cross-shell, tolerant and asymptotic deductions above are written proofs; the finite regression is not a proof of those deductions and does not exercise a positive retained C4 case.

The extracted H in (2) is finite and is not guaranteed to retain a fixed fraction of every earlier prefix; the pivot can move with the scale. Sparse superlinear C4 remains outside the dense extraction hypothesis, and C5 need not become linear in the pivot-extracted subrow. Doubled affine charts give genuine B3 subrows by Section 3a, but a fixed chart of positive lower cubic density has not been forced. This is not a solution of the original unrestricted all-budget root, or a proof that a weak counterexample yields a genuine one at cubic height. No upstream filing and no Lean verification claim.
