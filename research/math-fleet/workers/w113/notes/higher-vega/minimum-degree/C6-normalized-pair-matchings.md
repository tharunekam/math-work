# Fractional pair matchings force an ordered sequence of six-cycles

Consider the finite nine-class graph in C6-boundary-half.md, with all class
weights positive and every vertex of positive weight. The relevant degree
is weighted degree with the total vertex weight normalized to one. In the
landmark application these weights are just normalized vertex counts. Suppose
each pair X_i,X_j supports a nonnegative coupling of their normalized vertex
measures: its marginals are the original weights divided by x_i and x_j, and
it gives positive mass only to actual edges. For equally large unweighted
parts the hypothesis is equivalently an ordinary perfect matching in each
of the three bipartite graphs. For unequal parts it is the normalized
fractional matching condition. It does not require the physical degrees to
be constant in any individual pair.

**Conclusion.** The graph maps weight-preservingly to a finite ordered
sequence of six-cycles. Every position within a column has the same weight;
columns can have different weights. For r<s the only edges from position a
in column r to column s go to positions a+1 and a+4 modulo 6. By the
ordered-column sparse-half theorem in endpoint/Cyclic-equality-family.md, it has a fractional half with unordered
energy at most (5−sqrt(13))/72 < 1/50. The usual endpoint rounding gives
an ordinary floor(n/2)-vertex set under uniform physical vertex weights.

## What the degree identities force

Write μ_i for the probability measure on X_i and q_ij for the probability
of an edge for independent μ_i,μ_j samples. For k distinct from i,j, the
two X_k neighborhoods of the endpoints of any X_i,X_j edge are disjoint.
Integrate their μ_k masses against the pair coupling. The marginal equations
give q_ik+q_jk≤1. Let v_i be the mean density of the two vertical pairs
incident to X_i. Averaging the original degree bound on X_i gives

    1/3 ≤ 2t_i v_i + sum_{j ≠ i} x_j q_ij.

On summing, the right-hand side is at most 2 sum(t_i)+sum(x_i)=1. Since all
x_i,t_i are positive, every inequality is equality. The verticals are
complete, the three q's all equal 1/2, and every X vertex has weighted
degree exactly 1/3. We also have 2t_i+(x_j+x_k)/2=1/3. Substituting
x_i=t_i+1/3−s gives 3t_i=s. All X classes thus have the same mass x and
each X vertex has total μ-normalized degree one into the other two classes.
The vertical completeness forbids any A_i–B_i edge.

## The levels and all cross-level incidences

Use i modulo 3, and for u in X_i define a(u)=μ_{i+1}(N(u)). Its backward
degree into X_{i−1} is 1−a(u). For any oriented edge u in X_i to v in
X_{i+1}, the two neighborhoods in X_{i+2} are disjoint; their masses are
1−a(u) and a(v). Hence a(u)≥a(v). Both a-means are 1/2, so equality holds
on every positive atom (u,v) of the normalized pair coupling. In particular
each vertex has at least one equal-valued matched predecessor and successor.
All three distributions of a agree by transport under the three couplings.
On a matched pair the two disjoint neighborhoods in the third phase exhaust
that phase, since their masses add to one and each vertex has positive mass.

Fix v in X_{i+1}, choose a matched predecessor u, and take w in X_{i+2}
with a(w)<a(v). An edge from w to u would imply a(w)≥a(u)=a(v).
Exhaustion then forces v to see w. Conversely, any edge from v to w
requires a(v)≥a(w). Thus every vertex sees all strictly lower values in
its forward phase and none of the strictly higher ones. The backward rule
is obtained by rotating phases.

## Each individual level is a six-cycle blow-up

At a common value a let l>0 be its probability in each phase and let L be
the probability of smaller levels. Within that value the forward degree is
a−L, and the backward degree is l−(a−L). These degrees are constant on
each phase. The total measure of edges from one level-part to the next is
both l(a−L) and l(l−a+L). Consequently a=L+l/2 and each within-level
bipartite graph is half-regular on its own vertex masses.

For completeness, select one vertex u of this level in phase 0. Its half
neighborhoods in phases 1 and 2 are Y_1,Y_2, and write Z_1,Z_2 for their
complements. Every vertex of Y_1 sees precisely Z_2, since it cannot see
Y_2 and must see half the part. Likewise Y_2 sees precisely Z_1, and these
two complete rectangles saturate all degrees between the two phases.
A vertex u' in phase 0 cannot meet both Y_1 and Z_1: their two neighborhoods
already cover phase 2, leaving no possible neighbor of u' there. It therefore
sees one of Y_1,Z_1 entirely and sees the corresponding half of phase 2.
The half-degree of a vertex of Y_1 into phase 0 now gives two equal parts
in phase 0 as well. The six parts, two opposite parts per phase, are a
six-cycle. Each has actual mass x l/2. This argument uses neither identical
individual weights nor any independent labeling choice across levels.

## The outer column and the physical half

Order the levels from high to low. Within each level choose cyclic labels
on its six-cycle so that the opposite pair of phase i has labels i,i+3.
Such a cyclic labeling exists for any prescribed bijection of its three
opposite pairs with residues modulo 3, by rotation or reflection.
Between different levels the preceding rule gives both of positions
a+1,a+4 in the latter column as the only forward neighbor positions.
The six A/B classes form a subgraph of the six-cycle with edges A_i–B_j
for i≠j. Its opposite pairs are A_i,B_i. Put this column last and use
labels i+1,i+4 for its i-th opposite pair. Its six masses are all t=s/3,
and its two complete links to X_i give exactly the same intercolumn rule.
The ordered column graph consequently contains the physical graph under
the weight-preserving quotient, with the same vertex masses after summing
each fiber. A fractional selector on the quotient lifts by using its
selected fraction throughout the fiber. Its mass is preserved and its
physical unordered energy is no greater than the quotient energy.

The ordered-column theorem used above is bound to W113 commit
fabfb55440c4f1adf3c26764ff403207f935221f. Its source is the sibling
endpoint/Cyclic-equality-family.md.
