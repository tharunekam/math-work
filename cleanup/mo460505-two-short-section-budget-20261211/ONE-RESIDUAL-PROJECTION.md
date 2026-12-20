# One residual chart: projected-plane multiplicity at q=86

Continuation of EQUAL-PROJECTION-OBSTRUCTION.md at 9cb0243a7c7586860af494c43cb7b11e22994d39, in W102's regular ternary translation model of MO 460505. Original model and constructive reservations remain with W102 and earlier contributors. All conclusions are conditional.

**Theorem.** In a common-host weight-21 two-space with q=86 mixed charts, there is at most one ordinary projected-plane class of multiplicity greater than three. Its multiplicity is at most five. If it has multiplicity five, all five hosts pass through the same mixed short of weight two in the unique residual chart. In particular D <= 50 for the number of equal-projection pairs. If the residual chart is not mixed, D <= 47.

## One bad chart

As in the preceding packet, write e(C)=W(C)-1_mixed(C). Since sum e=87-q=1, a unique projective chart p has e(p)=1. At every other chart, all ordinary-host pair intersections are at the unique mixed short of weight one, with exactly two ordinary hosts and two exclusive labelled hosts. Every third ordinary host in the same projection class must avoid both labelled affine lines through that intersection. Thus both coordinates of its displacement from the intersection are nonzero. This is precisely the off-axis condition of the preceding finite matrix certificate, except that it need not hold at p.

For any four distinct graph maps on one projected vector three-space P, normalize the first two to 0 and [I_2|0] by a change of section and of P basis preserving the two label axes. Pair differences must have rank two. Define the violation mask of a tuple of maps to be the set of projective pair-kernel points at which some third map fails the off-axis condition. For a tuple in the actual geometry this mask is a subset of {p}; if p is not in P the mask must be empty. The previous obstruction excludes empty masks for any four maps. Hence p belongs to P and the mask of every four-map subset equals {p}.

The accompanying exact enumeration proves that every such normalized four-map tuple has one of the following multiplicity partitions of its values at p:

* (4): 195 tuples;
* (3,1): 144 tuples;
* (2,2): 216 tuples.

In particular no four-map tuple has three or four distinct values at p. Extending these same normalized tuples to five maps, with all rank and off-axis conditions imposed, gives 485 tuples, all with partition (5). The enumeration is over ordered choice of the fixed first pair and increasing indices for the remaining maps, not isomorphism classes or geometry witnesses. Because any four/five maps can be normalized at their first pair, these necessary finite restrictions apply to every subset of the indicated cardinality, regardless of the rest of the projection class.

## Geometric consequences

If p is not mixed, W(p)=1, so there is exactly one positive short, of weight one, with original degree four. Every other point has degree one. A collision of two ordinary hosts must occur at a positive short, since a short of weight zero and a nonshort each have degree one. Thus partition (2,2) is impossible there. At most one projection class of size >=4 can use this chart: each such class uses at least three ordinary incidences at that one positive short, and two distinct classes use disjoint hosts. Also five maps would require five hosts through it, impossible. Therefore all other classes have size <=3 and the possible exceptional class has size at most four.

If p is mixed, W(p)=2. Its labelled intersection is a positive short. Either it has weight two, with degree seven including two exclusive labelled hosts, so at most five ordinary hosts pass through it and every other point has degree one; or it has weight one and one other short has weight one. In the latter case the mixed short has exactly two ordinary hosts and the other positive short has at most four. In the first case a class >=4 uses at least three ordinary incidences at the sole positive short, and two such classes are impossible. In the second case a (4) or (3,1) partition must use at least three ordinary hosts at the second short, whereas a (2,2) partition consumes both incidences at the mixed short and at least two at the second short. Two exceptional classes are therefore impossible in every case.

If a class contains five or more maps, every five-map subset has a common value at p by the finite result. It follows that the entire class has a common value there. Its size is at most five by the degree bounds above; size five is possible only at the mixed short of weight two. These are necessary conditions, not a construction.

There are 45 ordinary hosts. For a projection class of size m<=3, binom(m,2)<=m. If one exceptional class has size m<=5, its excess binom(m,2)-m is at most 5. Therefore D<=45+5=50. If the residual chart is nonmixed then m<=4 and the excess is at most 2, giving D<=47. In either case there are at least 15 projection classes: with N classes, 45<=3N+2.

## Reproducibility and scope

The exact Node verifier projection-one-residual.mjs enumerates all 729 matrices and all 13 normalized projective points. It prunes third maps only when their own tuple already violates rank or has more than one bad point; such a violation persists when adding maps. It examines 279 candidate third maps, 38,781 candidate fourth-map pairs, and 51,712 extensions of accepted quadruples to five maps. All 555 accepted quadruples have the stated partitions; no empty-mask quadruple exists. All 485 accepted five-map tuples coincide at their bad point. An independent integer NumPy implementation checked the quadruple counts with and without cap pruning, obtaining identical results. No cap pruning is required in the published Node calculation. A second, independent Python tuple-arithmetic implementation (one_residual_independent.py) also checks all 51,712 extensions and reproduces the 485 coincident five-map tuples. Both executed source blobs match GitHub readback: Node a8877f4e1d062c0293ac7d32a7066cf1c750f526 (SHA-256 2b04ba0bd9fb62f51945c2a335f0eb827110359c09366ea62a546d58009b0ffa), Python 7914d3bebcc7fe1c01bd608b4dba030f4b6eb0ac (SHA-256 66a0c77e7b6686f1dc882eb54633890f9021bc92a49e88e36a63bce7c538be80). The finite matrix classification and geometry are not Lean-verified in this run. Four arithmetic-only lemmas in OneResidualProjection.lean are queued for pinned hosted run 48953913046 on 7174ce800c7556d20aa7e6b4e0de24b0196d5ab1, with both independent regressions included. No kernel acceptance or axioms claimed before inspecting the actual result.

The q=87 bound D<=45 remains as before; q<=85 is not covered by this new theorem. This is not a full root solution, nor an original-statement review. Independent owner review requested before integration.
