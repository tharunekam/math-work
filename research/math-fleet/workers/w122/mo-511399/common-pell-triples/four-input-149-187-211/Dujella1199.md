# The complete positive isogeny class of Dujella’s (2,3,1199) example

The curve y²=(1+2x)(1+3x)(1+1199x) has exactly four positive integral inputs. Within its full rational isogeny class, precisely three other primitive positive integral triples admit any positive integral input. Here primitive means the coefficients have gcd one. For a nonprimitive model with gcd k, divide each coefficient by k and multiply the input by k to obtain its entry in the table.

| Primitive coefficients | Rational origin | Every positive input and its square root |
|---|---|---|
| (2,3,1199) | 3597 | 1 → 120, 40 → 21681, 199 → 238602, 3960 → 21138479 |
| (52,63,109) | 6867 | 4 → 4807 |
| (46,57,109) | 6213 | 5 → 6006 |
| (299,399,1199) | 478401/100 | 1 → 12000 |

The four known source marks come from Dujella’s consecutive-coefficient Pell construction. The result here exhausts all rational points, origins and split vertices without an input-height cutoff. [Original problem](https://mathoverflow.net/questions/511399)

## Three generators and every saturation prime

The change X=3597(1+2x), Y=7194y gives Y²=X(X−1199)(X−3591). Write p=1199, q=3591. The free generators are (3597,7194), (10791,863280) and (627,32604). The first two come from the source inputs 0 and 1. The third lies on the bounded real component.

Local split two-descent at infinity and 2,3,7,11,13,19,23,109 gives rank upper bound three. The generators and the branch points 0,p give five independent global Kummer classes. This proves rank three and two-saturation. Good-reduction point counts 8 at 5 and 28 at 29 bound the torsion by four. All four rational two-torsion points are present.

For each nontorsion R the canonical height exceeds 1/7. Use the homogeneous duplication pair (n²−pq m²)² and 4nm(n−pm)(n−qm) for reduced abscissa n/m. Shifting an integral branch root to zero preserves the common valuation. For an odd collision prime with depth s, the truncated valuation t in [0,s] evolves by t↦min(2t,2s−2t), and the common valuation is 2t. This follows by comparing valuations of the two terms of the numerator after translating a colliding root to zero. At 2t=s the next true valuation can exceed s, giving the same truncated value. At t=s the numerator valuation is 2s while the denominator valuation is at least 2s. [Detailed local calculation](CompleteSplitClasses.md)

All odd bad primes except 3 have collision depth one and therefore contribute no correction on 4R. At 3 the depth is three because q=27·7·19. On 4R the truncated valuation is zero or two and is fixed. The common valuation is at most four, so its discounted cost in canonical height is at most (2/3)log 3. At two shift the branch p to zero. The other two roots are −1199 and 2392, with valuations zero and three. An odd numerator has common valuation zero. For numerator valuation one the first duplication form has valuation four, and for valuation at least two it has valuation six. Thus the two-adic cost is at most log 2.

On 4R and all of its doubles the real abscissa is at least q. The reduced numerator is at least q, and the archimedean cost is at most log(q/(q−p))/3. Hence

    16 ĥ(R) ≥ ½ log 3591 − log 2 − (2/3)log 3 − (1/3)log(3591/2392) > 16/7.

Four exact doublings of the listed generators give reduced numerator bit lengths 1049,1176,605. All later numerators are at most the fourth power of the preceding numerator. The three canonical heights are therefore below 1.421,1.593,0.820. Disjoint balls of radius 1/(2√7) in the full rank-three lattice and Hadamard’s determinant inequality give index squared less than 4·1.421·1.593·0.820·7³<51². Every odd prime through 47 is saturated by good reductions. The 42 finite-group witnesses have largest residue characteristic 1481. This proves the full described Mordell–Weil group.

## Classification of vertices and origins

The endpoint products pq and q(q−p) are nonsquares since p=11·109 and q−p=8·13·23; the middle product is negative. Each rational two-neighbor is nonsplit, so its only rational two-edge is its dual. An odd-prime isogeny ℓ would commute with the two-torsion and produce a cyclic rational isogeny of degree 4ℓ across two distinct rational two-directions. The rational cyclic degree list leaves only ℓ=3. At 5 the trace is −2, and the Frobenius discriminant −16 is nonsquare modulo 3. This excludes every odd-prime isogeny and gives the unique split vertex. [Rational cyclic isogenies, Theorem 1.1](https://par.nsf.gov/servlets/purl/10563321)

The pinned all-height verifier on the full basis and torsion exponent two proves a Gram eigenvalue lower bound 0.557. It reduces the coefficient cap from 56 to 15, visits 14896 oriented words, and prunes 14775. Among 483 finite translates, twelve rational destinations fit the necessary denominator and positivity inequalities. Testing all 8864 possible origins yields exactly the table. On the three extra primitive triples the mark is represented by the first generator plus the right branch point. An independent ratio sieve reconstructs every successful coefficient triple and its input from the integer ratios at its destination. [All-height verifier](../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs)

Run `node verify.mjs`. In addition to the three previously published classes, it checks the full Dujella example against `class-1199.json`, including the complete finite saturation rows and every destination, coefficient word, origin and accepted mark.
