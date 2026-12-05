# Exact geometry of the positive difference graph

Written mathematical advance for the open root, not a checked Lean theorem. This is a structural reformulation of B3 and an exact across-scale constraint. It uses neither a continuum limit nor a numerical deadline.

Let A be an integer B3 set, with at least three elements, and D={v-u:u,v in A, u<v}. Each d in D has unique ordered endpoints (u(d),v(d)): cancel a two-sum collision by padding with a common member of A and apply B3.

## The difference graph is a bipartite line graph

For distinct x,y in D, with x<y, one has the exact equivalence

    y-x in D  iff  u(x)=u(y) or v(x)=v(y).                  (1)

For the forward implication write x=b-a, y=d-c, y-x=f-e with a<b, c<d, e<f. Then b+f+c=a+e+d. B3 equates the multisets. Since each of the three oriented differences is strictly positive, this equality is a balanced directed multigraph with three directed edges: a->b, e->f, d->c. Its indegree and outdegree agree at every vertex. Every nonempty finite balanced directed multigraph decomposes into directed cycles (follow edges to a repeated vertex and remove that cycle). Here no edge is a loop, so three edges must form a single directed 3-cycle. The only descending edge is d->c; hence the other two edges are the ascending path c->d, in either order. In particular the x-edge is a subedge of the y-edge, sharing its lower or upper endpoint. Conversely, edges sharing a lower or upper endpoint differ in length by the difference of their other endpoints, in D.

Consequently the graph on ANY subset X of D, with adjacency |x-y| in D, is the line graph of the bipartite graph with a left and a right copy of A and edges u(x)_L--v(x)_R, x in X. This classification is exact, including when the endpoints lie in completely different shells. No modular lifting is involved.

Conversely, unique positive difference endpoints and (1) imply B3. In an equality of two three-term sums, cancel any common elements. If at most two terms remain on each side, B2 (equivalent to unique positive differences) suffices. Otherwise pair the three left terms with the three right terms. Their three differences are nonzero and sum to zero; reversing the equality if needed, two are positive and sum to the magnitude of the third. By (1) and uniqueness of difference endpoints, the three oriented differences must be the edges of a directed triangle after reversing the negative edge. Thus their endpoints balance, contrary to the two multisets having no common element. This gives a new exact characterization of B3, not merely a necessary counting inequality.

## Induced cycles have an arithmetic certificate

In the difference graph, every clique of at least three vertices is a star in the endpoint graph: if two edges share a left endpoint, a third adjacent to both must share that same endpoint, since the two right endpoints differ. The same holds exchanging left and right. In particular an induced cycle of length k>=4 in the difference graph must come from a simple cycle in the endpoint graph. Indeed consecutive edges meet, and the meeting endpoints of the two neighbors of any edge must be distinct (otherwise those neighbors would be adjacent). No nonconsecutive edges meet by the induced condition. Therefore k is even, and every original endpoint occurs once in each of the odd and even edge classes. For the cyclically ordered numeric labels x_1,...,x_k this gives

    x_1+x_3+...+x_(k-1) = x_2+x_4+...+x_k.                (2)

In particular, no induced odd hole exists. Every induced four-cycle on D is an *exact integer parallelogram*: its two opposite pairs have equal sums. The point is not that arbitrary four-term equalities are forbidden, but that membership of four neighboring gaps in D together with the two missing diagonals forces a specific four-term equality. This is a usable local restriction on the indicator of D across scales.

For any finite X subset D, write l_u and r_v for its left/right endpoint degrees. The number of edges of its difference graph is exactly sum_u binom(l_u,2)+sum_v binom(r_v,2); for each k>=3 the number of k-cliques is sum_u binom(l_u,k)+sum_v binom(r_v,k). Its induced four-cycles are exactly the rectangles of the endpoint graph (all four cross edges present). A rectangle corresponds to four distinct members of A, since both left endpoints must be strictly below both right endpoints.

## Full Cayley graph and fixed old-anchor tests

Consider the graph on Z with edges when the positive distance is in D. Every finite clique of size >=3 is a translate of a subset of A or of -A: subtract its least vertex and use (1) on the resulting positive differences, which share a common lower or upper endpoint. Any two distinct translates of A intersect in at most one vertex, by B2. The same holds for two distinct translates of -A. A translate of A and a translate of -A intersect in at most two vertices, by uniqueness of unordered two-sums. In particular the oriented translate containing any triangle is unique. Any larger clique, finite or infinite, is contained in that same translate, by applying the finite result to each added vertex and the triangle. Thus the maximal cliques are exactly the translates of A and -A; each edge lies in exactly two, one of each orientation, and each triangle lies in exactly one.

This has a particularly asymmetric consequence for D itself. For any fixed finite F subset A with |F|>=3,

    z+F subset D   iff   -z in A and -z<min(F).             (3)

To prove it, add the vertex 0 to the positive clique z+F and apply the preceding geometry. The unique oriented translate containing z+F is z+A, so it contains 0 and all its z+F vertices are positive. Conversely, if -z in A below min(F), each z+f is a positive difference. Likewise

    z-F subset D   iff   z in A and z>max(F).

This time the unique orientation is z-A. Thus every fixed old positive triple has only finitely many positive-difference translates (none at positive shifts for A subset Nat); every reflected old triple has infinitely many. More explicitly for two old anchors a<b, a positive shift z>0 with z+a,z+b in D has either -z in A or z+a+b in A, using the two possible common endpoints in (1). For A subset Nat only the latter is possible, and it is sufficient. Hence for a finite nonnegative old prefix P and z>0 the hit count h(z)=|(z+P) intersect D| obeys h(z)<=2, and

    binom(h(z),2) = # {a<b in P : z+a+b in A}.

For |P|>=3 the upper bound follows from (3); the exact second moment follows from the two-anchor identity. Unlike a marginal packing inequality this specifies all high-translate overlaps, with old endpoints held fixed.

## Critical growth consequences, including induced rectangle counts

Assume the hypothetical counterexample has c H^(1/3)<=|A intersect [0,H]|<=C H^(1/3) for all sufficiently large H, with fixed c>0. Every interval of length H contains O((H+1)^(1/3)) members of A uniformly in its location, by counting their distinct unordered triple sums within an interval of length 3H.

For any interval J of H+1 consecutive positive integers, put X=D intersect J. Choose P=A intersect [0,H], m=|P|. For each d=v-u in X at most one p in P equals u. For all remaining pairs (p,d), the map to p+v-u has multiplicity at most two: if p+v-u=p'+v'-u', B3 equates {p,v,u'} and {p',v',u}. Since the negative endpoint in each record differs from its positive endpoints, multiset equality implies u=u' and {p,v}={p',v'}. There are at most two orderings. Values of the map lie in a window of at most 2H+1 integers, so

    (m-1)|X| <= 2(2H+1).

Consequently |X|=O(H^(2/3)) uniformly over J. For X=D intersect [1,H], its size is also Omega(H^(2/3)), using all pair differences of P. This is the signed-window estimate in difference-graph form. The endpoint degrees of the bipartite graph for X are O(H^(1/3)) uniformly, since each endpoint's possible partners lie in a single translated interval of length H. Thus the difference graph has maximum degree O(H^(1/3)).

There are Theta(H^(4/3)) induced rectangles in the difference graph on D intersect [1,H]. For the lower bound, every four members a<b<c<d in P yield the four distinct labels c-a,d-a,c-b,d-b, which give a rectangle with absent diagonals by (1). The endpoint pairs uniquely recover the four members, so at least binom(m,4) rectangles occur. For the upper bound choose a vertex, then its two neighbors in the rectangle, one sharing its left endpoint and one its right endpoint. These specify the opposite edge uniquely if it exists. The number of choices is at most |X| times the square of its maximum degree. The same upper bound is uniform in translated windows.

For comparison, the number of ordered Schur triples (x,y,x+y) in X=D intersect [1,H] is exactly sum_a k_a(k_a-1), where k_a=|A intersect (a,a+H]|. Each is an ascending triangle on three endpoints, with two orders for its short edges, by (1). The sum is finite, and is Theta(H) under the critical hypothesis: sum_a k_a=|X| and each k_a=O(H^(1/3)); the lower bound comes from P.

## Limits of the result and next mathematical obligation

The earlier TwoScaleCorrelation.md and TranslatedMatchings.md already prove old-difference exclusion for fourth correlations. DyadicDifferences.lean rules out a difference and its double. The new formulation is the full line-graph and Cayley-clique classification, induced-cycle equality (2), orientation-sensitive arbitrary old-anchor identities (3), and rectangle counting, rather than another signed-window lower bound. The official desk brief inspected on December 5 does not contain a clique/line-graph result. This is not a priority claim over the literature.

For the full root one needs to show that no locally sparse D with these arithmetic graph restrictions is realized by an infinite A having critical lower growth, or construct one. The power-law rectangle count and Schur count do not conflict with the usual finite examples. In particular there is no justification for treating arbitrary critical D as random or concluding that a forbidden induced odd cycle must occur. A possible next route is a multiscale arithmetic removal/extension principle for the exact graph, using the rigid old-anchor overlaps rather than just the total number of differences. No such principle has been proved here.

## Independent sanity check

Enumerated every normalized subset of [0,24] of sizes 1 through 5, 12,951 candidate sets, by direct multiset triple sums. Exactly 1,097 were B3. For every candidate, the conjunction of unique positive differences and (1) agreed with the direct B3 test (including all negative examples). In the B3 cases, checked 13,284 adjacency pairs, 3,580 ordered-up-to-permutation Schur triangles, 261,340 positive difference translated-triple cases and 848 induced four-cycles. All passed. These checks are finite sanity tests, not a proof of the general statements, and not Lean receipts.

Reproduction: Python standard library only.
```python
from itertools import combinations, combinations_with_replacement
for n in range(1, 6):
    for tail in combinations(range(1, 25), n-1):
        A = (0,) + tail
        sums = [sum(t) for t in combinations_with_replacement(A, 3)]
        b3 = len(set(sums)) == len(sums)
        pairs = list(combinations(A, 2))
        D = {b-a:(a,b) for a,b in pairs}
        b2 = len(D) == len(pairs)
        if b2:
            for x,y in combinations(sorted(D),2):
                u,v = D[x]; p,q = D[y]
                if (y-x in D) != (u==p or v==q):
                    assert not b3
                    break
            else:
                assert b3
        else:
            assert not b3
        if not b3:
            continue
        for x,y in combinations_with_replacement(sorted(D),2):
            if x+y in D:
                u,v=D[x]; p,q=D[y]
                assert (v==p and D[x+y]==(u,q)) or (q==u and D[x+y]==(p,v))
        for F in combinations(A,3):
            for z in range(-24,49):
                assert all(z+f in D for f in F)==(-z in A and -z<min(F))
        for Q in combinations(D,4):
            es=[(x,y) for x,y in combinations(Q,2) if abs(x-y) in D]
            if len(es)==4 and all(sum(x in e for e in es)==2 for x in Q):
                opp=[(x,y) for x,y in combinations(Q,2) if abs(x-y) not in D]
                assert len(opp)==2 and sum(opp[0])==sum(opp[1])
```

## Receipt audit (separate from the graph argument)

At branch snapshot 05dc6531048ad9b7f676fb4f99426ea80842a2dd the worker STATE remains IN_PROGRESS and its depth-15 field is stale. The four final hosted receipts, plus depth15-progress.json for seeds [0,80), give contiguous half-open ranges [80,9732),[9732,19385),[19385,29037),[29037,38690) with all complete and respective node counts 1420726015,1520066998,952479364,1508493540. Adding 33608892 local visits gives 5435374809. The shared hashes match the aggregate receipt; hosted run 47496292885 reports completed/success at ef8b97e. No replay was performed.

The newer depth15-independent-complete.json records a separate strict enumeration of 28,289 seeds, 2,884,997,469 visited prefixes, zero depth-15 rows and optimum 154/243. At the audit the Actions API for run 47499924933 still reported queued despite this committed completion receipt; retain the distinction rather than calling the hosted conclusion independently confirmed. Run 47501726016 at cf02cf8 reports success and the corresponding depth15-witness-kernel.json records the core finite witness, cubic deadlines and upstream NtupleCondition check with exit status zero and only standard axioms. Neither lower-bound native enumeration is thereby a kernel proof. Later run 47506775127 was queued, research run 47508426181 pending. No CI failure to repair was identified. The root desk and upstream PR search still showed no accepted exact root proof.
