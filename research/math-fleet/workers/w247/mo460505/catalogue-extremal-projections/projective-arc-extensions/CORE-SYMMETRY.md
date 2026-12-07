# An involution cannot preserve the dual-STS(13) core

In any 2-(66,6,1) design extending one of the two 26-point cores described in MATCHINGS.md, the stabilizer of the thirteen specified core blocks has **odd order**. For the noncyclic STS(13) core its order is 1 or 3. This is a restriction on an individual 66-point direction design. W102 proved an odd-order result separately for the automorphism group of a *full* (133,3,13) geometry in `research/lefttosolve/mo-460505/INVOLUTIONS.md`.

## Proof

The action on the thirteen core blocks induces an automorphism of the STS(13). It is faithful. Fixing each core block fixes each core point, which is determined by its three incident core blocks. This fixes every edge of the disjoint-triple graph D. Each outside point is determined by its unique perfect matching of D, so it too is fixed. The cyclic STS(13) has automorphism group of order 39, which finishes that case.

On the noncyclic STS(13) all three involutions have the following two properties: their action on D fixes exactly **twelve edges**, and one of their fixed graph vertices has no neighbor among the fixed vertices. The second fact excludes every invariant perfect matching, since the neighbor matched to that fixed vertex would also have to be fixed.

Here are the small data for one representative, using the first list of triples in `core-triples.json`. On the thirteen original point labels the involution is (1 4)(2 3)(5 6)(7 8)(9 10). Its fixed triples are
{0,5,6}, {0,7,8}, {0,9,10}, {0,11,12}, {2,3,11}, {1,4,12}.
The triple {0,11,12} meets every one of the other five. Among the six fixed triples there are seven disjoint unordered pairs. Of the ten interchanged pairs of triples, five are disjoint. Thus twelve D-edges are invariant.

Suppose this involution extended to the design. It would interchange the 40 outside perfect matchings in twenty pairs. Each matching M meets its distinct image in a single edge. This edge is fixed; conversely every fixed edge in M belongs to the image as well. Therefore each outside matching contributes exactly one incidence with a fixed edge, giving forty incidences altogether. Each of the twelve fixed edges belongs to four outside matchings, giving forty-eight incidences. This contradiction excludes the involution. Cauchy's theorem finishes the assertion about odd order.

The finite data can be checked without a group library by running `node core-symmetry.mjs`. The script enumerates all possible injective images of a generating noncollinear triple. Closure under taking the third point determines the whole permutation. It checks all three involutions directly. The two input types have respectively six and 39 automorphisms.

## Consequence for a classical projective outside design

The four-point traces of the 130 noncore blocks form a 2-(40,4,1) design on the outside points. The same finite tables show that for **every** order-three core automorphism of either STS(13), its action on D fixes only one edge. Thus the induced permutation of the outside four-blocks fixes only one block.

If the outside design is the point-line geometry of PG(3,3), this eliminates all core-preserving automorphisms of order three. The fundamental theorem of projective geometry represents such a collineation over the prime field F3 by a linear map. Scale its representative A so that A³=I. For N=A−I this gives N³=0. A nonidentity element has N nonzero. If rank N is one then ker N has dimension three and contains multiple fixed lines. Otherwise, since all Jordan blocks have sizes at most three in four dimensions, ker N has dimension two and gives one invariant projective line. A Jordan block of size at least two has vectors v,Nv with N²v=0 and Nv nonzero. Their span gives an additional invariant line distinct from ker N. In either case there is more than one invariant line. This contradicts the core count.

In particular a 66-point extension of the noncyclic core with this classical outside design must have trivial core stabilizer. For the cyclic core the only remaining possible nontrivial prime divisor is thirteen. Krčadinac classified all S(2,6,66) with an order-thirteen automorphism, obtaining the three catalogues considered here. Their outside designs on the specified cores have just thirteen projective subplanes of order three, whereas PG(3,3) has forty planes. See the published [classification and catalogues](https://web.math.pmf.unizg.hr/~krcko/results/steiner.html) and the parent README for the projective subplane census.

This argument does not require the outside design to be classical for the involution obstruction. The additional order-three obstruction uses the indicated classical outside incidence structure.
