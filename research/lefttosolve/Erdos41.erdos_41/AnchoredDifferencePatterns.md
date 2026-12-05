# Exact translates of difference patterns with a single anchored edge

Written research, not a Lean receipt or root solution. This extends the clique and old-anchor identities in PositiveDifferenceGraph.md to nonclique patterns, including isolated vertices. No finite deadline search is involved.

Let A be an integer B3 set and D its set of positive differences, each with unique endpoints. Fix a finite pattern F in Z with f<g in F and h=g-f in D. Write h=b-a with a<b in A. Put

    U={b+f-j : j in F},    L={a-f+j : j in F}.

Call t a hit when t+F is contained in D. Every hit is of exactly one of two types, distinguished by the endpoints of t+f and t+g:

* Common upper endpoint v=t+f+b in A. Their lower endpoints are b and a respectively.
* Common lower endpoint u=a-t-f in A. Their upper endpoints are a and b respectively.

These alternatives follow from the exact difference graph lemma in PositiveDifferenceGraph.md (or directly by comparing the three positive differences t+f, h, t+g via B3). They are mutually exclusive by distinctness of the two labels.

**Theorem.** The upper-type hits are exactly {v-b-f : v in A, v>max U} if U is contained in A; otherwise there are at most two upper-type hits, in the entire integer line. The lower-type hits are exactly {a-f-u : u in A, u<min L} if L is contained in A; otherwise there are at most two lower-type hits. If an exceptional branch has two distinct hits, the missing-anchor positions (the j with b+f-j not in A for the upper branch, or a-f+j not in A for the lower branch) must form a clique for the distance graph with gap set D.

Proof. In the upper branch, t+j=v-(b+f-j). If all U anchors are present, positivity is precisely v>max U, and this proves the formula in both directions. Otherwise fix one missing alpha=b+f-j not in A. The unique representation t+j=y-x>0 yields v+x-y=alpha. Because alpha is not in A, y differs from v and x. Any uncancelled signed sum p+q-r, r distinct from p,q, uniquely determines its negative entry r and unordered positive multiset {p,q}: compare two representations by B3, first match the two negative entries, then cancel them. Thus the fixed alpha determines y and the unordered pair {v,x}; there are at most two choices for v, hence for t. If two distinct hits t1,t2 exist, then for every missing j the positive pair must be {v1,v2}. Its negative vertex equals v1+v2-b-f+j. Therefore the missing positions are a translate of a subset of A, and all their pair distances are in D.

The lower branch has t+j=(a-f+j)-u. With all L anchors present the formula follows. For a missing beta=a-f+j not in A write t+j=y-x>0, so y+u-x=beta. The same uncancelled signed uniqueness gives at most two choices for u. If both occur, the missing positions are reflected into A by the formula for the common negative entry x=u1+u2-a+f-j. This proves the clique assertion as well.

For A contained in the nonnegative integers, the lower branch is impossible once t+f>a, even if L is present. The theorem then gives a particularly simple tail dichotomy: a pattern containing one fixed old gap has infinitely many positive translates into D exactly when U is contained in A (for infinite A), i.e. it is a reflected copy of an A-pattern. Otherwise at most two translates above that threshold are possible. If F has at least three members and is not a clique, neither U nor L is contained in A, so it has at most four hits globally. If both missing-position sets have a nonedge, the global bound improves to two. These statements hold for any sizes and locations of the other offsets.

## A uniform high-window consequence

Fix an old prefix P subset A with max P=M, and make a graph on the positive differences in a window wholly above M, with adjacency only for gaps from D(P). Every edge joins differences with common upper endpoint v and lower endpoints in P: the other orientation would have both upper endpoints in P and hence length at most M. Every nonisolated connected component is therefore a complete graph of differences from one v to old lower endpoints in P. Distinct components cannot share that v, because all differences to old lower endpoints have mutual gaps in D(P).

In particular, a difference with both endpoints beyond M is isolated in this graph. No high translate of a pattern having two nontrivial connected components in its D(P)-gap graph can have a connected image; and any nonclique pattern with an old edge has at most two high translates as above. This is an exact discrete restriction across widely separated scales, not a continuum or modular approximation.

## What remains

For a fixed old h, the two-point overlap D intersect (D-h) is already determined by A, and the new argument controls arbitrary higher overlaps even with disconnected patterns. However D has sparse critical scale H^(2/3), not positive ordinary density. A recurrence theorem for dense triple-sum sets cannot automatically be applied to D. In particular, a fixed nonclique F with an old gap would have to be shown to recur at least three times above its anchored threshold, or infinitely often, by using the positive lower cubic density hypothesis. No such implication has been proved; the bound does not settle the root.

Independent small exact audit: all normalized B3 subsets of [0,19] of sizes 3 through 6 (438 accepted rows), every realized normalized pattern of size 3 or 4 containing an edge from D (9,914 patterns). Compared the endpoint split and full present-anchor formulas with exhaustive actual translates, and checked the at-most-two bounds on absent branches (9,366 exceptional branch hits). No double-exception branch occurred in this small range, so its further clique assertion rests on the written proof above. No Lean kernel verification is claimed.
