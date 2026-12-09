# Pinned contact stress, cubic forests, and diameter bending

2026-12-08 UTC. w57 generation 2. Written mathematical lemmas only, not Lean-verified or independently reviewed. Input: MINIMAL-CORE-PARALLEL-CUTS.md (minimum hereditary local core and strict-slack partition principle), TERMINAL-HARMONIC-CORE.md, STRICT-RIGID-CUT-CONES.md. Work at the ORIGINAL coordinates of a minimum-cardinality hereditary local diameter core H of an original global optimizer A, with diameter D>1. Write U for the unordered unit pairs of H, T for the unordered diameter pairs, h=|H|. A terminal is an endpoint of a pair in T. No assumption of global optimality at cardinality h is made.

## 1. Strict positive spanning after contracting diameter components

Let P be any partition of H into k>=2 nonempty blocks such that the two endpoints of every diameter pair belong to the same block (in particular the connected components of the graph (H,T), or any coarsening). For every unit pair xy crossing two blocks i,j, orient x in i and y in j; put e=y-x. On the 2(k-1)-dimensional space V of block velocities v_i modulo common translation (fix v_1=0), define the row

    L_xy(v) = e dot (v_j-v_i).

Then the only v satisfying L_xy(v)>=0 on every crossing unit pair is zero.

Proof: Suppose v is nonzero. Coarsen P further by grouping blocks of identical velocity. Translate each resulting block by t times its velocity, t>0. There are at least two resulting blocks. No original diameter pair crosses them, since none crosses P. Every crossing original unit pair has squared distance change exactly

    2t L_xy(v) + t^2 |v_j-v_i|^2 > 0.

Every other crossing pair already has strict lower slack; ALL crossing pairs have strict upper slack. By finiteness, for all sufficiently small positive t every crossing distance lies strictly between 1 and D. The blocks moved rigidly (translations), and t tends to zero, contradicting the strict-slack partition principle for H. This is a genuine second-order argument; weak first-order inequalities alone do not suffice for an arbitrary locally optimal configuration without the hereditary minimality assumption.

Identify the rows with vectors in V* using Euclidean coordinates. Finite convex separation gives 0 in the full-dimensional interior of their convex hull: otherwise a nonzero v has nonnegative pairing with all rows (if there are no rows the conclusion of the preceding paragraph fails). Consequently at least 2k-1 crossing unit pairs are required. Moreover there are strictly positive coefficients lambda_xy on EVERY crossing unit row such that

    sum_(xy crossing unit) lambda_xy L_xy = 0.

For an explicit existence argument, let m be the number of rows and s their sum. Take epsilon>0 with m epsilon<1 sufficiently small that -epsilon s/(1-m epsilon) belongs to their convex hull (0 is interior). Express this point as a convex combination of the rows. Multiply that combination by 1-m epsilon and add epsilon to every coefficient. The resulting coefficients are positive, sum to one, and give zero. Thus there is an all-positive compression stress on the quotient contact graph, with force balance at each block. Balance at block 1 follows because total force over all blocks vanishes. No force balance at individual vertices within a nonsingleton block is asserted.

## 2. Pinned subset sparsity and cubic forests

Let S be ANY nonempty subset of nonterminal sites of H. Partition into one block H minus S and one singleton per site of S; the first block is nonempty because diameter endpoints exist. Every diameter pair is internal to the first block. The theorem of Section 1 gives

    # {xy in U : x in S or y in S} >= 2|S|+1.        (1)

In particular, fixing all other sites, the only weakly contact-expanding infinitesimal velocity on S is zero; and there is a strictly positive stress on all unit edges incident to S, balancing forces at each site of S. The corresponding pinned unit-contact rigidity matrix has rank 2|S| (otherwise a nonzero kernel vector gives a weak motion).

Writing d(x) for unit degree within H, and e(S) for the number of unit pairs internal to S, double-counting (1) gives

    e(S) <= sum_(x in S) (d(x)-2) - 1.              (2)

Taking S a singleton recovers d(x)>=3 for a nonterminal. More significantly, the subgraph INDUCED by all degree-three nonterminal sites is a FOREST. Indeed a cycle would give a nonempty set S of its vertices with e(S)>=|S|, contradicting (2), since all d(x)=3. This excludes, for example, a closed cycle of nonterminal cubic contacts regardless of edge angles and face geometry. Degree is taken in H, not the whole original A.

Here is a quantitative consequence specific to triangle-free H. Let c be the number of degree-three nonterminals, b the number of nonterminals of degree at least four, and t the number of terminals (h=c+b+t). If c>0 and the cubic forest has f components, its internal edge count is c-f. Since its vertices have full H-degree three, the number of unit edges leaving this forest is c+2f. Every site of a triangle-free one-separated configuration has at most five unit neighbors: angular gaps between consecutive rays are strictly greater than pi/3. Every terminal has at most three unit neighbors, since for a diameter partner y of x every other z satisfies

    (z-x) dot (y-x) >= |z-x|^2/2 > 0,

so those rays are in an open semicircle. The total external capacity for the forest is at most 5b+3t. Hence

    c+2f <= 5b+3t,    h+2f <= 6b+4t.

Use f=0 when c=0; the same final inequality holds. All terminals are exposed hull vertices by the displayed dot-product inequality. Their number is at most 4D: if at least three, the polygon of terminals in hull order has consecutive edges of length >=1, while its perimeter is bounded by the total variations of the two Cartesian projections, at most 2(range x + range y)<=4D. Each projected coordinate has total variation twice its range along a convex polygon. For two terminals the bound holds directly since D>1. Thus

    b >= (h-16D)/6.

A minimum hereditary core of quadratic size in D cannot be mostly cubic. In the special case b=0 its size is at most 16D (indeed h+2f<=4t). These counts are on H, not A; no lower bound of quadratic order on h is proved.

## 3. Every nonrigid weak motion bends diameter chords at different angular rates

This independent lemma allows arbitrary site velocities, not just block translations or rigid cuts. Write J for positive rotation by pi/2. Suppose a velocity assignment v_x at every x in H satisfies the weak first-variation conditions

    (y-x) dot (v_y-v_x) >= 0   for xy in U,
    (y-x) dot (v_y-v_x) <= 0   for xy in T.

For a pair with zero first variation, its relative velocity is perpendicular to its displacement; define its unique real angular rate a_xy by v_y-v_x=a_xy J(y-x). This definition does not depend on orientation. If the velocity is NOT a global infinitesimal rigid motion (v_x=b+omega Jx), then there are at least two zero-variation diameter pairs with distinct angular rates.

Proof: If there are no zero-variation diameter pairs, choose omega=0. If all such rates agree, choose their common rate omega. Subtract the global infinitesimal rotation by setting w_x=v_x-omega Jx. All first variations are unchanged. Every zero-variation diameter pair now has equal endpoint velocities w_x=w_y. Since v is nonrigid, w is nonconstant. Partition H by identical w values and translate each block by t w, t>0. All cross unit pairs become strictly longer by the positive squared relative speed term, and all cross diameter pairs have strictly negative first variation (the zero rows are internal). Other pairs already have strict slack. For small t>0 this contradicts the strict-slack partition principle. This also handles the empty family of zero-variation diameter pairs.

Denote the minimum and maximum angular rates of zero-variation diameter pairs by a_-<a_+. There MUST be a zero-variation UNIT pair whose rate lies in [a_-,a_+].

Proof: Suppose there is no such unit pair. Set omega=(a_-+a_+)/2 and r=(a_+-a_-)/2. Let w_x=v_x-omega Jx. For each zero row xy of original length d, the moved pair x+t w_x, y+t w_y has squared length exactly d^2(1+t^2(a_xy-omega)^2). Every zero diameter row has |a_xy-omega|<=r; every zero unit row has |a_xy-omega|>r. Choose a real M strictly larger than r^2 and strictly smaller than every squared zero-unit rate difference (if no zero unit rows, take M=r^2+1). Scale the entire linearly moved placement by (1+t^2 M)^(-1/2). For all nonzero t the old zero unit rows strictly lengthen and the old zero diameter rows strictly shorten. All strictly signed first derivatives retain their sign for sufficiently small t>0 because the scaling is 1+O(t^2); all inactive pairs retain strict slack by finiteness and continuity. This gives a one-separated labeled placement of diameter strictly less than D arbitrarily close to H, contrary to its local minimum property. This particular interval argument also works for a local minimum without the hereditary hypothesis, provided the zero diameter family is nonempty.

Consequently the only weak motions with no diameter bending-rate spread are rigid; any candidate nonrigid weak motion must have a unit angular rate in the closed diameter rate interval. Merely having a large family of zero-variation unit contacts is not enough. The proof is an explicit second-order dilation correction rather than an appeal to a positive-definite Hessian. It does not conclude strict containment in the interval; endpoint equality is an unresolved case.

## 4. Exact scope and next obligation

These two independent necessary conditions hold on the same hereditary core H extracted at original coordinates, so they can be combined. A degree-three cycle cannot occur there; an attempted collective flex preserving diameter chords at one common angular rate is impossible, even when it is not a two-block rigid flex. To use this toward Erdős 99, one would need to force a cubic cycle, a prohibited flex, or an incompatible bending-rate interval from the original near-unit triangle packing and global comparison. Neither the >n/14 near-triangle packing nor the >n/19 nonunit arithmetic matching on A has been transferred to H. No assertion that an approximate triangle becomes exact, no smaller-cardinality global optimum assumption, and no proof of the unrestricted root is made. No native checker claim or upstream submission.
