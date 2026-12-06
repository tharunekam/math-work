# Global non-unit obstruction to thinning critical-witness fans

W121 generation 38. Auxiliary exact finite mathematics, not the Erdős 165
asymptotic root. Continues ProtectedPairPunctures.md and
TightGainUncrossing.md. The latter treated tight orientation obligations;
here the obstruction is genuinely simultaneous and overspent.

## 1. Rank after protecting triples, and exact single-arc classification

Let A be a semicomplete loopless digraph on r>=3 slots. Its fan F(A)
has vertices u,v and t_i,x_i,y_i in each slot, edges uv, ux_i, vy_i,
t_i x_i, t_i y_i, and x_i y_j exactly for arcs i->j.

For H of size three let F_H be the induced graph after deleting u,v
and t_i for i in H. It has rank either r or r+1: all x attain r;
semicompleteness bounds every independent set by r+1. The following
argument gives its exact rank without any choice of orientations.

Call i good for H if either
(i) it has a bidirectional neighbor j in H minus {i}, or
(ii) there exist distinct j,k in H minus {i} with i->j->k->i.
Then alpha(F_H)=r iff every slot i is good for H.

Indeed, any independent set of size r+1 has a full double slot i
and exactly one vertex in every other slot. Outside H and i those
vertices can be replaced by t_j. For j in H minus {i}, a bidirectional
incidence excludes both options x_j,y_j. Otherwise there is one
forced option, x_j if i->j and y_j if j->i. A conflict between
forced options is precisely a directed triangle i->j->k->i.
Conversely, if i is not good, these forced options are compatible,
and together with the full pair at i and t at every other slot
outside H they give r+1 vertices. This also proves the criterion
for arbitrary H (including H empty), as in the earlier protected
pair theorem.

Define the SINGLE-arc digraph D of A by i->j in D iff A contains
i->j but not j->i. Then the following are equivalent:

    alpha(F_H)=r for EVERY triple H;
    every vertex of D has indegree at most one and outdegree at most one.

Necessity: if i has two distinct single out-neighbors j,k, take
H={i,j,k}. Neither possible neighbor is bidirectional and there
is no arc from H minus {i} into i, so i is not good. The dual
argument applies to two single in-neighbors.

Sufficiency: fix H and i. If i has a bidirectional neighbor in H,
it is good. Otherwise choose two distinct j,k in H minus {i}.
Their incidences to i are single; the degree conditions imply
one incoming and one outgoing. Relabel so i->j, k->i are single.
If j->k is absent, k->j is single by semicompleteness. But then
k has the two single out-neighbors i,j, a contradiction. Thus
i->j->k->i, so i is good. This proof also works for any set H
of size at least three under the same single-degree restriction.

The number of singly oriented pairs in a feasible A is at most r
(sum the single outdegrees). This is attained by a directed cycle
of length r, leaving every other pair bidirectional. Consequently
the exact minimum number of bidirectional pairs in a simultaneous
rank-preserving thinning of the fully doubled fan subject to these
triple constraints is

    binom(r,2)-r = r(r-3)/2,

and the exact minimum number of cross arcs is r(r-2).
For r>=4 there is no tournament refinement satisfying all triples.

Moreover the inclusion-maximal feasible single-arc digraphs consist
of disjoint directed cycles (length at least three), with at most
one additional component which is either one isolated vertex or a
single directed edge. To prove this, the degree conditions decompose
D into directed cycles and directed paths, including isolated
vertices. If two path components exist, join the terminal of one
to the initial of the other by making that doubled pair single.
If one path has at least three vertices, close it into a cycle:
its endpoints form a doubled pair. Both operations preserve the
degree conditions. Conversely cycles have no free in/out slots,
and the remaining singleton cannot acquire a loop, while a path
on two vertices cannot add its reverse as a single arc.
Thus any inclusion-maximal feasible thinning has r or r-1
single pairs (the latter when a path component remains).

## 2. Realization by an actual triangle-free critical-edge witness

The triple caps are not artificial constraints. For every r>=3,
write H for a triple of slots and m=binom(r,3). Start with F(A),
and add s_H,p_H,q_H for every triple. The exterior edges are

    s_H p_H, s_H q_H,
    p_H u, q_H v, p_H t_i (i in H),
    p_H q_K for each arc H->K in any tournament on the m triples.

There are no other edges. Call this G(A). It is triangle-free:
the fan is triangle-free, p_H has independent fan neighbors u
and the three t_i, q_H has only v, and p_H q_K has disjoint
fan-neighbor and s-neighbor pools at its endpoints (H!=K).
Exterior cross edges are bipartite, s_H has two nonadjacent
neighbors, and no s_H touches the fan. This accounts for all
triangle types.

Let S={s_H}, W={p_H,q_H}. For an independent J in W, its gain
|J|-|N(J) intersect S| equals the number of triples whose full
p,q pair it contains. This is at most one by the tournament
cross edges. If the gain is one, with full pair at H, its fan
neighborhood includes exactly the puncture {u,v} union {t_i:i in H}
of that pair, and may include further t vertices from single p's.
The residual fan rank is at most alpha(F_H). With zero gain
the ordinary fan rank r+1 suffices. Conversely the pair at H
together with S minus {s_H} and a maximum independent set of
F_H has size m+1+alpha(F_H).

The reference set S plus all t_i plus u gives size m+r+1.
Therefore the EXACT ambient rank is

    alpha(G(A)) = m+r+1 iff all triple caps hold,
    alpha(G(A)) = m+r+2 otherwise.

The fully doubled fan satisfies all triple caps: every slot
has a different bidirectional neighbor in each triple.
Thus the fully doubled G has rank a=m+r+1 and n=3a-1.
The edge uv is critical, witnessed by S plus all t_i.
In that witness the private neighbors of each t_i are
exactly x_i,y_i; each p_H also meets its s_H and three t's,
each q_H has singleton s_H support, and the extracted double
slot fan is exactly F(A).

Every independent exterior block with positive gain overspends:
it has gain one and at least five core neighbors (u,v and the
three t's). No positive tight gain witness exists. In the
fully doubled graph every individual cross arc can be deleted
without increasing the ambient rank: the resulting single
digraph has one arc and satisfies the degree condition.
Nevertheless for r>=4 no simultaneous choice of one arc
per pair preserves the rank. In fact any rank-preserving
thinning of the fan alone retains at least r(r-3)/2 doubled
pairs, attained by the cycle construction. This is an exact
non-unit obstruction, even without individually forced
directions in the original graph. After any inclusion-maximal
fan thinning every remaining doubled arc is ambient-critical
relative to deletion of that arc; the degree-one condition
characterizes the exact obstruction to further thinning.

## 3. A quantitative constraint for arbitrary triple families

The same construction and rank equivalence hold if the triples
are restricted to any family P. For each i let L_i be the simple
link graph on other slots, with edge jk iff {i,j,k} belongs to P.
The single out-neighbor set and the single in-neighbor set of i
must each be independent in L_i: a pair adjacent in the link
would make i bad for that triple. Thus the total number of
single pairs is at most sum_i alpha(L_i), by summing the
outdegrees. This necessary constraint needs no assumptions
on triples not containing i. It specializes to the exact r
bound above when every triple is present.

The construction has degree-two support vertices and linear
order in its rank, so it is NOT a counterexample to the
deletion-critical surplus inequality or to the Ramsey upper
coefficient. It eliminates a purely local/unit-clause
thinning strategy, rather than establishing the existence of
this obstruction in rank-extremal graphs. The next genuine
global problem is to bound the family of overspent gain
constraints using deletion-critical degree and puncture
expansion. No asymptotic improvement, original-catalog
solution, or literature-wide novelty is claimed.
