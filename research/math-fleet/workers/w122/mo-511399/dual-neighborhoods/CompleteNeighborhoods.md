# Eight complete square-input classifications from coefficient-class neighborhoods

The following positive integers are **all** the inputs making (1+ax)(1+bx)(1+cx) square on their respective curves. Seven triples are additional to the earlier 381-curve and 531-curve input censuses and the strong common-mark list. The row (1,11,9890) was previously found by the common-mark search.

| a,b,c | Rank | All positive inputs | Upper exponent for X=abc x |
| --- | ---: | --- | ---: |
| 1,7,4551 | 3 | 9,120,649,6240 | 388 |
| 1,7,5062 | 4 | 2,23,240,722 | 606 |
| 1,8,5617 | 4 | 1,120,701,4095 | 606 |
| 1,11,9890 | 3 | 10,48,168,898 | 388 |
| 1,48,4084081 | 4 | 1,6,50,85084 | 606 |
| 1,60,518995801 | 7 | 2,14,70,8649929 | 1572 |
| 1,78,14897611 | 4 | 8,220,384,190994 | 606 |
| 5,7,2882 | 3 | 1,24,82,3432 | 388 |

On the rank-seven curve the four nonnegative square roots are 613833, 9573915, 104096579 and 4489276829948130 in the listed order. NewFourMarks.lean verifies the 32 positive examples and their order on the eight curves. Lean 4.33.1 reports no axioms for this finite theorem. The all-height exclusions use the independent analytic and arithmetic certificates below.

## Generating candidate triples

For two prescribed positive input heights u<v select a squarefree class d for (1+uA)(1+vA) at an individual prospective coefficient A. The necessary generalized-Pell equation is

    (2uvA+u+v)²−uvd V²=(v−u)².

The earlier complete continued-fraction norm routine in ../sadowski-special-fibers/pell_fibers.py enumerates positive solutions up to the coefficient bound. Recover A, test the square class exactly, and retain its two individual squareclasses [1+uA] and [1+vA]. Their prime support divides d(v−u), as the greatest common divisor of the two factors divides v−u. At a third proposed height q, the residues of valuations and quadratic characters of 1+qA at 24 primes are additive binary homomorphisms of squareclasses. A pairwise sum in these binary signatures identifies potential third coefficients. Direct integer square roots verify all three input heights. Normalize by the gcd of the coefficients and test the regular input. A signature collision can only add a candidate to this exact test.

We ran five complementary parameter grids. The seed class set contains 1 and every class supplied by an actual original coefficient. The common height list is in two_height_coefficients.py. Every output row, including numerical square roots where applicable, can be reconstructed by the scripts.

| Anchor source | Maximum anchors | Class selector | Coefficient cap | Third-height set | Anchor pairs | Individual coefficient incidences | Three-height cells | Four-or-more cells |
| --- | ---: | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 31 common heights | 168 | d=1 | 10^120 | 670 | 465 | 28,326 | 55 | 8 |
| 11 published five-mark triples | 1,500 | seed classes | 10^36 | 670 | 59 | 2,223 | 103 | 61 |
| 11 published five-mark triples | 100,000 | seed classes | 10^240 | 670 | 77 | 16,757 | 122 | 79 |
| Common plus published anchor pairs | 1,500 for published | seed classes plus squarefree divisors of 30 at common anchors | 10^36 | 670 | 506 | 14,286 | 269 | 88 |
| 78 four- and five-mark seeds | 20,000 | seed classes | 10^80 | 686 | 388 | 25,008 | 544 | 427 |

After taking unions by primitive coefficient triple, the five grids return 70 four-mark and eleven five-mark models. All eleven are known published examples. Of the seven new four-mark models none has a fifth input, by the all-height calculation. An additional two-height replacement on the seven new seeds and all their fixed coefficient pairs through coefficient 10^500 produced 13,905 primitive curves. Direct exact testing to input 131,072 and all supplied heights gave ten four-mark curves, all already identified. The six-mark root remains open.

## Proof of completeness and independent verification

Use the earlier uniform elliptic-logarithm method in ../sadowski-special-fibers/AllHeightCensus.md, on the monic cubic with roots −ab,−ac,−bc. PARI/GP 2.17 gives equal lower and upper ranks with the explicit generators in dual-curves-eight.json.gz. The enlarged input checks in dual_expanded_height.py verify the discriminant factorization, Szpiro bound σ<5, generator heights, duplication bound below 10^40, good-prime torsion test, and the Hajdu–Herendi starting bound log X<10^200 separately for each curve. Their exact root gaps satisfy bc−ab<4·10^16; this gives the same normalized period bound ω≥2/√(bc−ab)>10^-8. In dimension seven the Euclidean unit ball has volume 16π³/105>1, so the same covolume estimate used in ranks two through six gives subgroup index D<10^(13r) and the same coefficient bounds. The proof only requires finite index.

The Carlson logarithm calculator and two exact integer lattice certificates yield the displayed finite exponents. Complete generalized-Pell projection then gives the displayed four solutions on each row. FLINT 0.8.0 independently recomputed the real period and all required coefficient floors, verified the exact lattice lower bounds, and independently reran the original, slower norm routine through every final exponent. In total the final projections accepted 80,269 generalized-Pell norm candidates before the remaining exact square tests. Each resulting integer square identity was also checked in Lean.

In addition, PARI ellsaturation up to prime bound 1001 leaves the generated subgroup unchanged on all eight curves. We recovered integral transition matrices by height pairings, verified each group relation modulo explicitly exhibited rational two-torsion, and found absolute determinant one. No saturation assumption is used by the all-height proof.

For the rank-seven curve the signed subgroup ball through L1 radius eight, with all rational two-torsion translates and abscissae deduplicated up to sign, contains 217,091 distinct abscissae. Testing the four branch origins (torsion closure permits the two affine orientations) considered 5,890,845,696 possible pairs. Exactly one rational origin yielded two or more marked positive integral inputs: the original model, with the four displayed inputs. Smaller radii four and six gave the same model. Separately a shape search through reduced coefficient-ratio numerator and denominator bound 160 on all sixteen oriented shapes tested 62,440 primitive curves through input 65,536. It recovered the eight source shapes and one further singly-marked curve (115,137,262) at input 2.

## Reproduction

Use Python, SymPy, python-flint 0.8.0, PARI/GP 2.17, and the pinned sibling scripts in ../sadowski-special-fibers (add that path to PYTHONPATH). The published eleven-model input is ../fixed-pair-sections/published-eleven-input.json. Build threeclass_join.cpp with C++17 and GMP. For example:

    python threeclass_expand.py dual-neighborhood-seeds.json 20000 80 | ./threeclass_join dual-expanded-heights.txt
    python verify_dual_certificates.py dual-curves-eight.json.gz
    lean NewFourMarks.lean

For the pure d=1 grid supply an empty JSON seed list and trailing class argument 1 to threeclass_expand.py with exponent 120. For the class cube supply the published eleven seeds, anchor bound 1500, exponent 36 and trailing argument 1,2,3,5,6,10,15,30. The archive stores PARI rank receipts, full interval/lattice certificates and exact finite projections for the eight theorems. The prior independent_ball.cpp and its headers in ../marked-curve-ranks reproduce the signed-ball search from dual-rank7-source.txt. Its result fields are described in indexed_origins.hpp.
