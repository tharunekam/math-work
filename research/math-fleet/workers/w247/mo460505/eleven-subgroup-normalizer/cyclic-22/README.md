# A direction design with elevenfold symmetry has full automorphism group C11

**Theorem.** If an automorphism of a Steiner 2-(66,6,1) design has order eleven, then the full automorphism group of that design is cyclic of order eleven. In particular a design admitting a cyclic or a dihedral group of order twenty-two does not exist. The remaining purely C11 construction problem is open here.

The [normalizer argument](../CYCLIC-NORMALIZER.md) shows that its order-eleven subgroup P has normalizer P or C22. A centralizing involution acts freely on the six eleven-point orbits, so the second possibility would give three regular C22 point layers. The finite calculation below excludes that possibility. A separate orbit-counting argument then excludes elements elsewhere in the full automorphism group.

## The cyclic development

Suppose C22 acts with three regular point orbits. Use coordinates (a,x) with a=0,1,2 and x modulo 22. The involution sends x to x+11. It has no fixed points, so each invariant block contains exactly three antipodal pairs. The 33 such pairs are covered once, and yield exactly eleven invariant blocks. They form one C22 block orbit of length eleven, since no size-six block can be stabilized by an element of order eleven. A representative of this short orbit uses one pair in each layer. If it used two in the same layer, its eleven translates would cover more than the eleven antipodal pairs there. Independent shifts of the three layer origins make its representative {0,11} in each layer. There are six full block orbits of length 22 remaining.

Let the six-by-three matrix M describe the layer multiplicities in these six full representatives. Each row sums to six. Each column u sums to twelve because each point occurs in thirteen blocks including one short block. The unused within-layer distances are 1 through 10, each needed once, so ∑ binomial(uᵢ,2)=10 and u·u=32. A pair of layers must cover the twenty differences other than 0 and 11, so u·v=20. A sorted column must be one of (0,1,2,3,3,3), (0,2,2,2,2,4), (1,1,1,2,3,4). Listing a sorted first column, permuting the second and recovering the third by the row sums leaves five matrices up to permutations of representatives and layers. No additional design symmetry is used.

## Within-layer shapes and coordinate fits

Represent each nonempty cell by a subset of Z/22 up to translation. A cell must avoid antipodal pairs and cannot repeat an undirected difference. Sizes 0,1,2,3,4 have respectively 1,1,10,50,80 such translation classes. Assign cells to each layer so that their internal differences cover exactly 1 through 10. Choose as first layer one with as few assignments as possible. Its assignments are reduced by common multiplication of all coordinates by any unit modulo 22. The other two layers remain unrestricted.

For a pair of layers, each shared row supplies a difference rectangle. Repetition inside that rectangle rules out the shapes immediately. Translating the two cells relative to one another shifts their rectangle by one element of Z/22. The six rows must tile the twenty prescribed differences. After testing every assignment of shapes to all three layers for this necessary pair condition, only 306 triples of layer shapes remain.

| Matrix | Internal shape counts in layer order | First-layer representatives | Compatible three-layer shape triples | Coordinate fits |
| --- | --- | ---: | ---: | ---: |
| 0 | 1200,1200,1200 | 120 | 0 | 0 |
| 1 | 1200,1920,80 | 8 | 4 | 0 |
| 2 | 1200,80,1920 | 8 | 12 | 0 |
| 3 | 1920,1920,1920 | 192 | 0 | 0 |
| 4 | 80,80,80 | 8 | 290 | 0 |

The first implementation enumerates the relative shifts in the two layer pairs containing the first layer. In each pair an independent shift by 11 in the other layer permits the first row's relative shift to be taken in 0 through 10. A row occupied in all three layers now prescribes its shift in the third pair as the difference of the other two shifts. Rows with only two occupied layers have no further cycle constraint. No triple of shapes has a compatible collection of shifts. The code would develop all 143 physical blocks and verify all 2,145 point pairs if a fit were reached.

The second implementation uses a meet-in-the-middle union-of-masks test for each layer pair, reproducing the 0,4,12,0,290 shape counts. It then works with whole rows. For each full representative, set its first occupied cell's origin to zero by translating that representative and try all 22 origins in every other occupied cell. Require its three actual cross-layer masks to be disjoint from those of earlier representatives. This check uses no third-pair consistency formula and no half-range layer normalization. Its 932, 1,516 and 876,786 search nodes in the three nonempty cases give no complete coordinates.

Run `node verify.mjs J` and `node independent.mjs J` for J=0 through 4. The complete primary per-anchor counts are in anchor-counts.json, and the independent per-matrix results are in independent-counts.json. Both searches have no node cutoff. Thus C22 is impossible, and N(P)=P by the previous normalizer theorem.

## Why the full group is already P

Let G be the full automorphism group. Every nonidentity element of an eleven-subgroup acts without fixed points: a fixed point for an element of higher eleven-power order would also be fixed by a power of order eleven. Hence an eleven-subgroup acts freely on 66 points, and the Sylow eleven-subgroups have order eleven.

For completeness construct the normal complement directly. On the left cosets G/P choose representatives t(C), using t(P)=1. For g∈G form the product over C of t(gC)⁻¹ g t(C), all factors in P. This is a homomorphism G→P: the intermediate representatives cancel after permuting the factors, which commute. A generator x of P fixes only the coset P, because any other fixed coset would give an element normalizing P. All its other cycles have length eleven, and their products conjugate x¹¹=1. The product at P is x. Thus the homomorphism restricts to the identity on P and its kernel K has order prime to eleven.

If K is nontrivial, choose a prime q dividing its order. The number of its Sylow q-subgroups divides |K|, so conjugation by P fixes at least one such subgroup Q. Let E be the elements killed by q in the center of Q. This is a nontrivial elementary abelian q-group normalized by P. No nonidentity member of E centralizes P, since the centralizer is contained in N(P)=P and E≤K. Therefore P acts freely on the nonidentity elements of E, and 11 divides |E|−1.

P permutes the point orbits of E. No E-orbit can be P-stable: its size is a power of q, whereas P acts freely on points. Thus E-orbits occur in packets of eleven equal-sized orbits. Their size is at most six. If q≥7 they must all be singletons, contradicting the faithful point action.

For q=2,3,5 use the fixed-point average. An automorphism of order q fixes at most 18−q points. Through a moved point there is at most one invariant block, since it would have to contain the point and its image. That block has at most 6−q fixed points, and each other block contains at most one fixed point. Without such a block the bound is thirteen. By counting pairs (g,x) with g∈E and gx=x, the mean number of fixed points over E is precisely the number of its point orbits.

| q | Largest orbit of E | Mean fixed points at least | Minimum group size, from the congruence | Mean fixed points at most |
| --- | ---: | ---: | ---: | ---: |
| 2 | 4 | 66/4 | 2¹⁰ | 16+50/2¹⁰ |
| 3 | 3 | 66/3 | 3⁵ | 15+51/3⁵ |
| 5 | 5 | 66/5 | 5⁵ | 13+53/5⁵ |

The final column uses 66 for the identity and 18−q for all other elements. In every row it is smaller than the lower bound. Thus K is trivial and G=P. The proof permits an arbitrary 2-(66,6,1) design throughout and makes no symmetry assumption on a 133-point geometry.
