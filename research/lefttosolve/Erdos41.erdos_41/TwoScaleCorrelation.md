# Simultaneous short fourth-correlations in two separated integer blocks

A new finite necessary condition, starting from the cross-block exclusion at the end of Multiscale.md (18f55c5). This is a written mathematical proof, not a root solution or a Lean checker receipt. It works for disjoint blocks with different diameters and keeps exact integer shifts, including prescribed divisibility.

Let P and Q be nonempty disjoint finite subsets of an integer B3 set A, of sizes m,n and diameters L,K. Write S=2P and T=2Q for the sets of unordered pair sums with repetitions, and M=m(m+1)/2, N=n(n+1)/2. By B2 (padding a two-term collision with a common third element), these are their exact cardinalities. Put

    r_P(d) = #{s in S : s+d in S},   r_Q(d) = #{t in T : t+d in T}.

All counts are for unordered pair sums, not the ordered quadruple normalization used in Multiscale.md.

## Exact global exclusion and bounded multiplicities

For any d>0 in the full positive difference set D(A), write d=b-a with a<b in A. If r_P(d)>0, write u+v-x-y=b-a with all four entries in P. B3 gives {u,v,a}={x,y,b} as multisets. If b were outside P, membership of b on the left would imply b=a; similarly a must lie in P. The two pair sums must therefore be b+t and a+t for a unique t in P, and conversely each t works. Thus r_P(d) equals m when both endpoints are in P and is zero otherwise. In particular

    r_P(d) r_Q(d) > 0  ==>  d not in D(A).

For d not in D(A), every representation u+v-x-y=d is uncancelled: a common entry would reduce d to a difference of two members of A. For a fixed positive vertex u, comparing two representations gives v+x'+y'=v'+x+y. Equality of multisets and v distinct from x,y force v=v'; cancelling recovers the negative pair. Hence the positive pairs belonging to distinct representations have disjoint vertex supports. Reversing the signs gives the same for negative pairs. Thus r_P(d) <= m, and similarly r_Q(d) <= n. These facts also show that for d in the common support, each block has a family of at least r_P(d)/8 (respectively r_Q(d)/8) representations with pairwise disjoint vertex supports: each vertex occurs in at most two representations, once on either side, and greedily choosing one representation deletes at most eight representations including itself.

## Finite simultaneous small-shift inequality

For integers H,q >= 1, let

    B = (floor(2L/H)+1)(floor(2K/H)+1)(2H-1)q,
    J = sum_{0<d<H, q|d} r_P(d) r_Q(d).

Then

    (2J + MN) B >= (MN)^2.                         (1)

The combinatorial proof of (1) works for arbitrary finite S,T of respective spans at most 2L,2K. Translate their minima independently to zero. Map (s,t) in S x T to

    (floor(s/H), floor(t/H), s-t, s mod q).

For each pair of bin indices, s-t takes at most 2H-1 integer values; the range has size at most B. By Cauchy-Schwarz there are at least (MN)^2/B ordered pairs of inputs having identical images. The MN diagonal pairs have shift zero. Every nondiagonal coincidence has s'-s=t'-t=d, with |d|<H and q|d. Positive and negative shifts contribute equally. For each positive d there are at most r_P(d) r_Q(d) coincidences (the bin labels may further reduce the count). This proves (1), without a modular lifting or limiting approximation.

In particular the common support of the two fourth-correlations, within any centered progression of the specified width, contains at least

    max(0, ((MN)^2/B - MN)/(2mn))

distinct positive integers, all excluded from D(A). This strengthens the one-block obstruction: the same exact integer d is simultaneously realized by two disjoint blocks, and cannot be an A-difference anywhere, even before or between the blocks.

## Consequence at two critical scales

Suppose L,K >= H >= 1, and m >= c L^(1/3), n >= c K^(1/3), for c>0. Put eta=c^6/2304. If

    H/q >= 576 mn/c^6,

then there are at least eta H/q distinct positive integers d < H, divisible by q, with

    r_P(d) >= eta m,    r_Q(d) >= eta n,
    d not in D(A).                                  (2)

Indeed B <= 18 LK q/H, M>=m^2/2, N>=n^2/2, and MN<=m^2 n^2. Consequently (1) implies

    2J >= m^4 n^4 H/(288 LK q) - m^2 n^2
       >= c^6 mn H/(288q) - m^2 n^2
       >= c^6 mn H/(576q).

There are at most H/q candidate shifts. Those with product less than eta mn contribute at most eta mn H/q; each remaining product is at most mn. Since J >= 2 eta mn H/q, at least eta H/q shifts remain. Each factor of a remaining product must meet the individual threshold in (2). The matching argument above gives linearly many vertex-disjoint exact four-term certificates in both blocks for every such shift.

For a hypothetical infinite counterexample, choose a sufficiently large fixed base b so every shell [b^j,b^(j+1)) has size comparable to b^(j/3) (subtract the global upper counting estimate from the lower estimate at the next endpoint). Use L=b^(j+1), K=b^(k+1) as upper bounds on diameters; the arguments and (1)-(2) remain valid with upper bounds. With j<k and k <= (2-delta)j for any fixed 0<delta<1, take H=L. The ratio H/(mn) grows exponentially in j, uniformly in such k. Therefore (2) applies even for moduli q growing like b^(delta*j/6), after increasing j. This gives common rich *exact integer* shifts at many pairs of different scales in arbitrarily fine divisibility classes. It differs from separate fixed-modulus moment estimates or the continuous signed-convolution countermodel.

## Many scales share the same exact shift

Fix the early shell j and H=b^(j+1). Let I be the later shell indices j<k<=(2-delta)j, with t=|I|. For a modulus q in the range above, let G_k be the shifts supplied by (2) for the pair (j,k). Every G_k has at least eta H/q elements, all in the same universe U={d:0<d<H, q|d}, whose size is at most H/q. For d in U put h(d)=#{k in I:d in G_k}. Then

    sum_{d in U} h(d) >= eta t H/q.

The elements with h(d)<eta t/2 contribute at most eta t H/(2q). Each remaining element contributes at most t. Hence at least eta H/(2q) distinct d have h(d)>=eta t/2. Each of these exact integer shifts is rich in the fixed early shell AND in a positive fraction of a logarithmically growing family of later shells. They are globally absent from D(A). In every participating shell there are linearly many vertex-disjoint certificates, not merely a modular wrap or a continuum limit.

This argument avoids the diagonal loss of a direct many-block energy estimate; it does not assert intersection over all shells. The linear number of supporting scales and their exact common shift could be useful in attacking a truly discrete multiscale incompatibility.

## Limits and target

The official desk brief (2026-12-04, https://lefttosolve.com/p/Erdos41.erdos_41/agent.txt) lists the earlier cubic-deadline equivalence, translated signed packing, omitted-digit bound, typical-scale concentration, continuous countermodel and mixed-window estimates. None of the listed notes states (1) or the simultaneous two-block consequence (2). No broader priority claim is made.

The common fourth-correlation supports may overlap each other without violating B3. The next missing step is to force a represented *ordinary difference* of A into one of these rich common supports, or to prove a stronger incompatibility from the disjoint certificates. A density lower bound on the common support alone does not accomplish that: D(A) is sparse. Three comparable fourth-correlations also do not automatically generalize the proof, because the diagonal count can already be as large as the Cauchy-Schwarz lower bound. The finite-deadline unboundedness theorem remains unresolved.

## Independent finite sanity checks

Python integer arithmetic tested all B3 subsets of {0,...,17} of sizes 4 through 7, all ordered disjoint bipartitions with both sides of size at least two, every width through twice the larger diameter plus two, and moduli 1 through min(5,H). There were 444 qualifying sets, 2,664 bipartitions, and 292,000 instances of (1), with no failures. In these small examples the RHS lower bound after subtracting MN is nonpositive, so the tests do not certify the asymptotic bound by themselves. They also checked the global exclusion, and the vertex incidence assertions for common shifts. Separately, all 1,716 splits into 6+7 of the depth-13 optimal B3 witness have nonempty common support, disjoint from its ordinary differences (maximum common support size 48). Direct tests on dense synthetic S,T checked (1) where its bound is nonvacuous, independently of B3. The proof above, rather than these finite tests, establishes the quantified inequality.

Reproduce the exact checks (standard Python only):

```python
from itertools import combinations, combinations_with_replacement as cwr
from collections import Counter

def sums(P):
    return sorted(x+y for x,y in cwr(P,2))

def corr(S):
    return Counter(y-x for x,y in combinations(S,2))

families = partitions = checks = 0
for k in range(4,8):
    for A in combinations(range(18),k):
        if len(set(map(sum,cwr(A,3)))) != k*(k+1)*(k+2)//6:
            continue
        families += 1
        D = {b-a for a,b in combinations(A,2)}
        for m in range(2,k-1):
            for P in combinations(A,m):
                Q = tuple(x for x in A if x not in P)
                S,T = sums(P),sums(Q)
                R,U = corr(S),corr(T)
                common = R.keys() & U.keys()
                assert not common & D
                assert all(R[d]<=m and U[d]<=len(Q) for d in common)
                for V,C in [(P,R),(Q,U)]:
                    for d in common:
                        rep = [(x,y,z,w) for x,y in cwr(V,2)
                               for z,w in cwr(V,2) if x+y-z-w==d]
                        assert len(rep)==C[d]
                        assert all(not ({x,y}&{z,w}) for x,y,z,w in rep)
                        for i,j in [(0,1),(2,3)]:
                            assert max(Counter(a for r in rep
                                for a in {r[i],r[j]}).values(),default=0)<=1
                partitions += 1
                L,K=P[-1]-P[0],Q[-1]-Q[0]
                for H in range(1,2*max(L,K)+3):
                    for q in range(1,min(5,H)+1):
                        B=(2*L//H+1)*(2*K//H+1)*(2*H-1)*q
                        J=sum(R[d]*U[d] for d in common if d<H and d%q==0)
                        MN=len(S)*len(T)
                        assert (2*J+MN)*B>=MN**2
                        checks+=1
print(families,partitions,checks) # 444 2664 292000

A=(0,3,8,27,52,92,110,232,338,490,705,887,1188)
D={b-a for a,b in combinations(A,2)}
count=mx=0
for P in combinations(A,6):
    Q=tuple(x for x in A if x not in P)
    R,U=corr(sums(P)),corr(sums(Q))
    common=R.keys()&U.keys()
    assert not common&D
    count+=bool(common)
    mx=max(mx,len(common))
print(count,mx) # 1716 48

for S,T in [(list(range(30)),list(range(50))),
            (list(range(0,90,3)),list(range(0,100,2)))]:
    R,U=corr(S),corr(T)
    for H in [10,30,60,100]:
        for q in [1,2,3,7]:
            B=(S[-1]//H+1)*(T[-1]//H+1)*(2*H-1)*q
            J=sum(R[d]*U[d] for d in R.keys()&U.keys() if d<H and d%q==0)
            MN=len(S)*len(T)
            assert (2*J+MN)*B>=MN**2
```
