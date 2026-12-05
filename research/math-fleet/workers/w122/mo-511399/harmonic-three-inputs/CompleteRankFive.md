# Two complete positive-input sets on rank-five Chebyshev fibers

There are exactly four positive integral inputs in each of two specializations of the harmonic four-mark construction:
    
| (a,b,c) | complete positive (x,y), y>0 |
| --- | --- |
| (4,21,1398037) | (2,32895), (3,59072), (6,163195), (16643,23267529792) |
| (8,517,79712049029) | (3,96324880), (4,147546597), (6,269666215), (19272739,1536269516091120432) |

Here y²=(1+ax)(1+bx)(1+cx). The five independent rational directions for each curve and rank-five upper bounds are in cheby-small-rank.jsonl. The first curve's extra direction was initially found by rational-height search, with an independent explicit two-descent character certificate in IndependentPoint.md. The rank-five groups do not force five integral inputs.

## Proof

Use the monic chart X=abcx, Y=abcy and five listed rational generators on each curve, in the exact order in cheby-archimedean.json. The proven initial height bounds are log X<10¹⁷³, the finite subgroup index D<10⁵¹ and the relation-coefficient bound M<10⁵⁰√(log X+40). The torsion is rational two-torsion, of exponent two. The independent height certificate includes discriminant factorizations, local reduction data and an explicit lower height bound. https://github.com/tharunekam/math-work/blob/c768a0d57d28976dc476e1d9cd3dfdf194cbbb27/research/math-fleet/workers/w122/mo-511399/elliptic-height-bounds/Chebyshev.md

For either curve let ω be its real period and take the five normalized unsigned real elliptic logarithms of the doubled generators. Their signs are absorbed into the integer relation coefficients. The Carlson interval calculation gives ω>10⁻¹². In the real logarithm of twice the subgroup-index multiple of an integral point, the reduced linear form has magnitude at most 2D/(ω√X), by bounding the integral from X to infinity on the positive monic model. At a chosen scale C=10^s and coefficient bound H=10^h, a six-dimensional unimodular lattice basis whose squared Gram–Schmidt lengths are all greater than 41H² forces its magnitude to be at least H/C. The integral is nonzero for an integral finite abscissa; equivalently a torsion value cannot supply an extra positive mark on either curve, since all its roots are negative. These are the finite-index linear forms and outward estimates of the W122 elliptic-logarithm argument.

For (s,h)=(865,140), the initial bound M<10¹³⁷ allows H=10¹⁴⁰. Exact leading Gram determinants give a shortest-vector exponent lower bound of 143.5 on both curves. Thus X≤(2D C/(ωH))²<10¹⁵⁷⁷. Substitution gives M<10⁵⁵. At (s,h)=(345,55) the shortest-vector exponent lower bound on each is 56.5 and therefore X<10⁷⁰⁷. Since x≤X, any positive integral input lies in the independently enumerated range x≤10¹⁰⁰⁰.

The complete W10 Pell projection uses 64 square classes and 128 continued-fraction streams on the first curve, giving 9,304 candidate norms, and 256 classes and 512 streams on the second, giving 2,452 candidate norms. In each case exactly the four displayed pairs survive the third-factor square test. The source algorithm w10_follow.py and its generalized norm search pell_fibers.py handle all positive solutions up to the bound by splitting the common divisor and reducing to convergents of a quadratic irrational with a specified modular root.

cheby-archimedean.json stores the full unimodular base changes and interval floor values, and cheby-deep-projections.json contains the complete Pell results. The independent Arb/FLINT replay used 3860-bit precision to check each real logarithm and the period, recalculate the determinants, and check all listed integer products. Both models passed. This concludes the unbounded classification of these two fibers.