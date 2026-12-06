# Every marked triple in eleven rational isogeny classes

Across the eleven distinct rational isogeny classes of the catalogued five-input examples for (ax+1)(bx+1)(cx+1)=y², exactly **25 primitive triples** admit a positive integer input. Eleven have exactly five inputs. The other fourteen each have exactly one. Thus a triple with six positive inputs must belong to a different rational isogeny class.

The table lists every primitive model in these classes. Each additional model is followed by its unique input in parentheses. Nonprimitive solutions follow by multiplying all coefficients by a common divisor of an input and dividing that input by the same factor. All 69 primitive model/input pairs pass direct integer multiplication; the aggregate check verifies eleven distinct j-invariants, coefficient order, gcd and distinct inputs. [Original examples and source history](https://www.comima.mg/en/resources/dujella-2026-c1-05-produit-carre-six-valeurs/)

| Five-input triple | All its positive inputs | Additional marked primitive triples (unique input) |
|---|---|---|
| 1, 2, 53 | 1, 8, 12, 25, 840 | 17, 26, 53 (1) |
| 1, 5, 26 | 1, 4, 24, 97, 17480760 | 3, 16, 128 (33) |
| 1, 8, 28440881 | 1, 666, 609960, 3555109, 20720703 | 5329, 15080, 20417 (493) · 5337, 15088, 20417 (492) · 5337, 42640, 28440881 (666) · 3160097, 14220440, 28440881 (1) |
| 1, 10, 1407 | 1, 36, 624, 1057, 96236 | 11, 74, 201 (12) · 127, 703, 1407 (1) |
| 1, 11, 316075 | 3, 15, 29, 28733, 237629 | None |
| 1, 24, 97 | 1, 3, 5, 26, 3480 | None |
| 1, 55, 276 | 4, 8, 17, 89, 4870844 | 13, 220, 288 (56) · 68, 275, 288 (1) · 221, 275, 276 (4408) · 221, 13475, 121716 (22080) |
| 1, 84, 10333 | 2, 11, 122, 399, 45010680 | None |
| 1, 571, 27409 | 47, 89, 189, 911, 564932600111 | 26838, 27408, 27409 (438536) |
| 3, 19, 7858099 | 8, 101, 161, 97921, 137861 | None |
| 5, 24, 3749 | 1, 7, 31, 145, 3432 | 149, 624, 3749 (1) |

## Certificates for the four remaining classes

The first seven complete class proofs are retained alongside this directory. They cover 21840f, the three previously audited lower-rank five-input examples, the Cassels-pairing example and the remaining rank-four and rank-five classes in the earlier rank corpus. [21840f](../AllOrigins21840f.md) · [(1,2,53)](../five-mark-1-2-53/README.md) · [Two further classes](../two-more-five-mark-classes/README.md) · [Cassels pairing](../five-mark-1-571-27409/README.md) · [Earlier ranks four and five](../five-mark-ranks-four-five/README.md)

For the four new classifications, divide the original coordinates Z=abc x+bc and Y=abc y by u² and u³ respectively. Here u=4 for (3,19,7858099) and u=1 elsewhere. We obtain Y²=Z(Z−p)(Z−q) in the resulting coordinates.

| Triple | p | q | Rank | Proven minimum height μ | Primes checked for saturation through | Word cap | Possible abscissas | Divisors inspected |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 1, 8, 28440881 | 199086167 | 227527040 | 4 | 9/8 | 22 | 6 | 12 | 431262 |
| 1, 10, 1407 | 12663 | 14060 | 5 | 6/8 | 19 | 16 | 91 | 162216 |
| 1, 11, 316075 | 3160750 | 3476814 | 5 | 9/8 | 30 | 18 | 25 | 97017 |
| 3, 19, 7858099 | 7858099 | 9331489 | 6 | 12/8 | 142 | 8 | 18 | 33933 |

The verifier checks each rational generator in weighted projective coordinates, all prime factors of the branch gaps, and all local two-Kummer images. Torsion generators together with the free generators give exactly 2^(rank+2) global classes, reaching the two-Selmer upper bound on each curve. The original mark points and previously known alternate rational charts supply initial independent points. The remaining independent points came from solving the elementary two-descent cover equations N=aU², N−pd²=bV², N−qd²=cW² with the missing square classes. The stored rational points alone suffice to prove the lower bounds. In the rank-six case two new points in (N,Y,d) notation are (4665429100,148296040054110,17) and (233287225,1451653086285,4).

Each curve has torsion exactly (ℤ/2)² by good reduction. Every possible rational odd-prime isogeny is excluded by an explicit nonsquare Frobenius discriminant. On all four curves both pq and q(q−p) are nonsquares and p(p−q)<0, so none of the three immediate two-isogenous neighbors has full rational two-torsion. Their unique two-isogenies are their duals, and odd-degree representations are preserved under two-isogeny. The original curve is therefore the only curve in each class capable of supporting any triple. [Isogeny and height argument](../five-mark-ranks-four-five/README.md)

## Minimum heights and integral bases

Six exact doublings bound each entry of the canonical-height Gram matrix. The four lower eigenvalue bounds, in table order, are 1.378793, 0.2048375, 0.1859035 and 0.8366105. Lower bounds use the symmetric interval error and Sylvester's criterion. Determinant upper bounds come from adding the same error to the diagonal. Matrix data are integral in units of 1/2000000.

Let R=2P, and let N/d² be its reduced abscissa. The abscissa exceeds q, and all three N, N−pd² and N−qd² are squares. On R and subsequent doubles use the integer duplication gcd bound K. At an isolated collision of roots to depth e the odd-prime contribution to K is at most ℓ^(2e), and is absent on doubles at depth one. At two use 2^(2e+2). The sole shared prime here occurs on (1,11,316075), with gap valuations 1,1,5 at two. Translate one root of the closest pair to zero, so the other roots have valuations e=5 and s=1. At numerator valuation t>0 the duplication numerator valuation is at most 2(e+s) unless 2t=e+s. In that case s<t<e and the denominator valuation is v(4)+2t+s. Together these give the uniform bound 2(e+s)+2. If the denominator is even, the duplication numerator is a unit. [Local duplication proof](../split-global-height/GlobalBound.md)

The four K values are 361949974227910656, 46656, 3748096000000, 13680577296. The real duplication estimate on R gives N³≤exp(24 ĥ(P))K q²/(q−p)². For the trial heights in the table, explicitly enumerate all d and square N up to that bound, using log 2>0.693. The four enumerations test 698540, 167, 156457, 202965 pairs, respectively. The reduced triples of squares yield one point, one point, zero and zero. Where one occurs its separately computed ĥ(R) exceeds 4μ. This proves ĥ(P)>μ on the full nontorsion group. The index in the full lattice is at most the upper subgroup covolume divided by the volume of a ball of radius √μ/2. The unit ball volumes in dimensions four, five and six are π²/2, 8π²/15 and π³/6. Integer comparisons using π>3.14 bound every possible index prime by the indicated saturation limit. Each odd prime in that range has enough independent finite-field reduction characters. Full two-descent excludes an even index.

## Integral charts from effective real logarithms

For any positively marked point, write Z=N/D in lowest terms. Necessarily Z>2q and q(q−p)D²<pN. The abscissa height is less than 2log Z, hence ĥ(P)<log Z+C₊/6 for the recorded upper duplication constant. We use the explicit lower bound of David on the doubled logarithms, where doubling removes the rational torsion. For all four curves, q<2.3·10⁸ gives the short-model coefficient height and j-height below 200 by their explicit rational expressions. Doubled basis heights are below 35. The largest period-area term is at most 3π√(q/(q−p))<40. Choose all Aᵢ=1000 and ℰ=e. For ranks at most six, the displayed constant c₄ is below 10⁵⁰², even using the coarse majorant 3·10¹⁶⁰·42⁹⁸·8¹⁷⁴·1000⁷. If M≥10³⁵⁰, put t=log M and choose B=⌈exp(1000)⌉(8M+8). The explicit theorem and Z≤q+16/|L|² would give M²<10⁵⁰⁶t⁹. At the threshold the opposite strict inequality holds, and M²/(log M)⁹ increases thereafter. [Stroeker and Tzanakis, appendix, pp. 17–19](https://www.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf#page=18)

The directed Carlson computations give ω≥1/3050, 1/23, 1/356 and 1/646 respectively. A lower bound δ on the signed doubled word's period distance implies Z≤q+(2/(ωδ))². Unimodular changes of basis, exact Gram determinants and complete finite nearest-residue searches give the word caps in the table. For six generators the final search splits the coefficients three against three. Prefix Schur complements and word-specific period distances leave 565, 5476, 3479, 3583 nonzero words up to sign, respectively, to evaluate with exact rational group operations and the four possible torsion translations. The common-origin reconstruction tests all divisors of N(N−pD) and verifies every resulting square product exactly. [Integral chart reconstruction](../EffectiveAllRationalCharts.md)

Run `node verify.mjs` to reproduce the four new complete classifications, and `node verify-eleven.mjs` to reproduce the eleven-class census from the individual certificates.
