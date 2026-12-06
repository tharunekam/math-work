# Tight exterior gain overlap and ambient-critical bidirectional fans

W121 generation 37. Exact auxiliary finite mathematics, not a solution to
Erdős 165. Builds on CriticalWitnessFans.md and FanDeletionProfile.md.
The distinction between independence edge-criticality and minimizing the
number of edges over all representatives is important.

## 1. Simultaneous tight gains and an uncrossing law

Use the previous residual decomposition G = F ⊔ S ⊔ W, with F a
semicomplete r-slot fan, S independent and anticomplete to F,
alpha(G)=|S|+r+1. For an independent J ⊆ W let B(J)=N(J)∩S,
U(J)=N(J)∩F, and g(J)=|J|-|B(J)|. Define the integer slack

    f(J)=3|B(J)|+|U(J)|-3|J|.

The exact fan deletion profile implies f(J)>=0 whenever g(J)<=r:
for nonpositive gain this is immediate, and for 1<=g<=r it follows
from |U|>=3g. The only negative possibility is g=r+1, U=V(F),
f(J)=-1. No gain exceeds r+1. Call J tight when f(J)=0.

Let J,K be tight and J∪K independent. Inclusion-exclusion and
B(J∪K)=B(J)∪B(K), U(J∪K)=U(J)∪U(K) give the exact identity

    f(J∪K) = 3|J∩K| - 3|B(J)∩B(K)| - |U(J)∩U(K)|.

Consequently

    3|J∩K| >= 3|B(J)∩B(K)|+|U(J)∩U(K)|

unless g(J∪K)=r+1, when the right side can exceed the left by
exactly one. This is stronger than just imposing separate cardinality
budgets on the two gain blocks.

Fix an independent I⊆W for which U(I) is a proper subset of V(F).
Then every subset of I has nonnegative slack, since terminal gain
would force all of F to be covered. On 2^I, f is submodular: its
two neighborhood-cardinality terms are coverage functions, and
-3|J| is modular. More explicitly,

    f(J)+f(K)-f(J∪K)-f(J∩K)
      =3(|B(J)∩B(K)|-|B(J∩K)|)
       + |U(J)∩U(K)|-|U(J∩K)| >= 0.

Thus for tight J,K⊆I both J∪K and J∩K are tight, and, because
both terms on the right are nonnegative, the exact identities

    B(J∩K)=B(J)∩B(K),  U(J∩K)=U(J)∩U(K)

hold. In particular overlapping fan-neighbor pools of tight sets
must come from common exterior vertices, and a nonempty common
fan-neighbor pool forces positive gain in their intersection.
The tight family is a sublattice of the Boolean lattice of I.
Its minimal nonempty members are disjoint and have disjoint
neighbor pools in both S and F. No claim is made that every tight
set is a union of minimal nonempty members (not true for arbitrary
sublattices).

Here is a useful unconditional cross-edge consequence. Let J_1,...,J_m
be disjoint independent tight blocks of positive gains g_i, and assume
their union J is independent. Write G0=sum_i g_i,
d_B=sum_i |B_i|-|union_i B_i| and d_U=sum_i |U_i|-|union_i U_i|.
Then g(J)=G0+d_B and f(J)=-3d_B-d_U.
Since f(J)>=-1, necessarily d_B=0 and d_U<=1. If G0<=r, terminal
gain is impossible, so d_U=0. If G0=r+1, terminal gain is necessary,
all of F is covered, and d_U=1. If G0>r+1 the union is impossible.
In particular two disjoint tight gain-one blocks sharing a fan vertex
must have a cross edge for r>=2, even if they have disjoint supports.
Two disjoint tight blocks sharing a support vertex must have a cross
edge in every case. This is a forced conflict on actual independent
witnesses, not a triangle-freeness claim about their quotient graph.


The terminal one-unit exception is genuinely sharp. For r=1 the core
is a five-cycle. Use two distinct support vertices s_1,s_2 and two
independent exterior pairs J_1={p_1,q_1}, J_2={p_2,q_2}, with each
pair adjacent to its own support vertex. Give p_1 core neighbors
u,t_1 and q_1 neighbor x_1; give p_2 neighbors v,t_1 and q_2 neighbor
y_1. There are no edges between the pairs. Each pair has gain one
and removes an optimum triple (leaving an edge), while their union
has gain two and covers all five core vertices, with overlap exactly
{t_1}. Every exterior independent subset has gain zero, one, or
two, and in the latter two cases contains the corresponding full
pair(s), so the exact exterior formula bounds the ambient rank by
|S|+2=4; equality is attained by S and an independent core pair.
Triangle-freeness holds because each added vertex has independent
core neighbors and there are no exterior cross edges. Both J_i are
tight but f(J_1∪J_2)=-1. Thus omitting the proper-core-neighborhood
hypothesis would invalidate union closure, and the one-unit
exception in the overlap inequality cannot be removed.

## 2. Tight punctures and forced orientations

Let A be a semicomplete fan digraph and A' any tournament obtained by
choosing one arc of every bidirectional pair. Consider an exterior
gain witness with 1<=g<=r and exactly |U|=3g. Section 1 of the previous
note classifies all such optimum punctures. In each case its residual
rank cap is preserved under A' precisely as follows.

* No endpoint removed: all deleted slots are complete, so every A'
  preserves the cap.
* Exactly u removed: the surviving partial vertex y_i requires the
  arcs k->i for every intact k; no other arc is required. For exactly
  v removed use i->k. This follows directly from the existing
  one-endpoint optimum classification, which holds for every
  semicomplete digraph.
* Both endpoints removed, retained edge in the single partial slot:
  g=r, so no cross-arc condition.
* Both endpoints removed, two partial survivors x_i,y_j: require
  i->j, i->k, k->j for every intact k, exactly as in the previous
  classification.

Thus, under the additional hypothesis that EVERY independent
exterior block of gain 1..r has tight puncture (or its rank cap is
otherwise known to hold in every tournament refinement), simultaneous
thinning of all bidirectional pairs is possible iff no pair of
opposite directions is forced by these witnesses. Nonpositive gains
impose no conditions since the full tournament core has rank r+1;
terminal gains cover the entire fan and also impose none. For positive
gains the exact exterior rank formula from FanDeletionProfile.md
proves both directions. This is a conditional thinning criterion,
not a claim that the additional hypothesis holds for Ramsey extremal
graphs. Overspent punctures require separate analysis.

## 3. Explicit edge-critical ambient family with every fan pair doubled

For every r>=1 and every tournament D on r slots construct the graph
G_r(D) with vertices u,v and six vertices t_i,x_i,y_i,s_i,p_i,q_i per
slot. On u,v and the t,x,y vertices take the fully bidirectional fan:
uv, u x_i, v y_i, t_i x_i, t_i y_i, and x_i y_j for all i!=j.
Let S={s_i} be independent and anticomplete to the fan. Add edges

    s_i p_i, s_i q_i, p_i u, p_i t_i, q_i x_i
    p_i q_j for every tournament arc i->j in D.

No other edges. G_r(D) is triangle-free: the core is triangle-free;
p_i sees the nonadjacent u,t_i, q_i sees only x_i in the core; all
outer cross edges go between the P and Q classes, with disjoint
core-neighbor and S-neighbor pools at their endpoints. The degree-two
s_i has nonadjacent neighbors p_i,q_i. This accounts for every
possible triangle.

The graph has n=6r+2 and alpha=2r+1. To see the latter, the independent
set S ∪ {t_i} ∪ {u} gives the lower bound. For J independent in the
P∪Q exterior, its gain over S equals the number of slots where both
p_i,q_i occur. The tournament D allows at most one such slot. At
gain zero, the core rank bound r+1 suffices. At gain one, the entire
outer pair in slot i removes u,t_i,x_i from the core. The remaining
rank is exactly r: if y_i is used then v and all surviving x_k
are excluded; if y_i is not used the remaining r-1 slots and v
have rank at most r. The exterior rank formula proves the upper
bound. Equivalently the removed triple is a tight one-endpoint
puncture requiring every incoming arc k->i.

Every edge is independence-critical. For a core non-cross edge use
the witnesses from CriticalWitnessFans.md and add all s_i. For
clarity, explicit witnesses for the other cases after deleting the
indicated edge follow (all unspecified s/t vertices in the listed
families are included as indicated).

* Delete core x_i y_j (i!=j): take p_j,q_j, all s except s_j,
  x_i,y_i,y_j, and t_k for k!=i,j. Size 2r+2.
* Delete p_i u: take p_i,q_i, all s except s_i, u, and all y.
* Delete p_i t_i: take p_i,q_i, all s except s_i, v, and all t.
* Delete q_i x_i: take p_i,q_i, all s except s_i, v, and all x.
* Delete s_i p_i: take all s, p_i, v, and all x.
* Delete s_i q_i: take all s, q_i, u, and all t.
* Delete outer arc p_i q_j: take p_i,q_i,p_j,q_j, all s except
  s_i,s_j, y_i,y_j, and t_k for k!=i,j. The opposite outer arc
  is absent because D is a tournament. This set has size 2r+2.

Each displayed set is independent after the specified deletion:
the only forbidden pair within it before deletion is that edge.
Deleting one edge increases independence rank by at most one, so
these prove exact edge-criticality for all edges.

The edge uv has exterior witness T=S ∪ {t_i}, of size 2r=alpha-1.
Relative to T, the private vertices of t_i are exactly x_i,y_i.
The private vertex of s_i is q_i, while p_i has support {s_i,t_i}.
Thus the double-slot fan extracted from this critical-edge witness
is precisely the fully bidirectional core (not just an arbitrary
induced fan). Every one of its r(r-1) cross arcs is redundant inside
the fan but critical in the ambient graph. The two directions of
each unordered pair are forced by distinct tight gain-one blocks,
whose shared core neighbor u forces their conflict; the outer
tournament realizes exactly one such conflict per pair.

In particular edge-minimal rank-preserving pruning cannot force
the witness fan to be a tournament, even in an edge-critical
triangle-free ambient graph, and the number of ambient-forced
bidirectional pairs can be quadratic in the number of slots.
The construction also establishes realizability of the incompatible
forced-orientation condition in Section 2. It is NOT an
edge-number-minimality or a Ramsey-extremality claim.

## 4. Scope relative to deletion-critical Ramsey research

These examples have minimum degree 2 (each s_i has degree 2) and
linear order in the independence rank. They do not satisfy the
deletion-critical inequality of CriticalSubgraph.md at large rank:
deleting N[s_i] costs three and lowers rank by at least one, whereas
f(a)-f(a-1) diverges. The obstruction isolates precisely what the
next argument must use: genuine deletion-critical degree or rank
puncture information, not just edge-criticality, local fan rank,
or an assertion that redundant arcs can be pruned.

The uncrossing law applies in deletion-critical graphs as well.
It is a necessary simultaneous-gain constraint, not a proof that
enough tight witnesses exist, nor that overspent witnesses can be
replaced by tight ones. Further work should bound the nonterminal
tight-lattice layers when |S| and degrees are large, or find a
replacement/puncture inequality that excludes exterior constructions
of the kind above at Ramsey scale. The asymptotic equivalent of
R(3,k) remains open; no coefficient improvement is claimed.
