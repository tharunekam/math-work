# An exact common-origin search in the Cremona catalog

All 51 split rank-two rational elliptic curves of conductor below 500000 with at least 28 listed integral abscissas on their minimal equation are fully classified here. The search on each selected curve includes every rational point, every admissible rational origin, and all positive integral coefficients and inputs. The 65 primitive coefficient triples comprise 53 with one positive input, eight with two and four with three. Database integral points select the 51 equations. The proof on those 51 uses Cremona's full Mordell–Weil bases.

| Primitive coefficients | All positive inputs |
|---|---|
| 3, 10, 253 | 2, 8, 3194 |
| 1, 8, 133 | 3, 10, 528 |
| 1, 64, 129 | 1, 15, 41 |
| 1, 11, 50 | 7, 34, 48 |

The per-equation records include the original allgens line, number of listed integral abscissas, coefficients of every primitive model and all positive square roots. Run `node run.mjs verify-rich rich-rank-two.json`. The same solver accepts other rank-one or rank-two split allgens rows via `node run.mjs catalog input.txt results.jsonl`. Its catalog mode reports all charts with at least five positive inputs. This document asserts completed results on the 51 named curves.

## Reduction to a finite box

Pass from the generalized integral equation to the monic cubic Y²=X(X−p)(X−q) by completing the square, scaling by 4 and 8, sorting the three roots and shifting the smallest to zero. All data are integral on this model. Denote by Z the raw abscissa. Divide roots and abscissas by gcd(p,q) for the common-origin ratio tests. A reduced abscissa N/D on the latter line must satisfy N>2q'D and q'(q'−p')D²<p'N, where p',q' denote the coprime root differences. The necessity and chart orientation are proved in [AllOrigins21840f.md](../AllOrigins21840f.md). They imply h(Z)<2log Z, where h is the ordinary logarithmic height of the raw abscissa.

The duplication forms in n,d are (n²−pqd²)² and 4nd(n−pd)(n−qd). The sums of absolute coefficients are below 10²⁸ on the rank-two catalog and below 10³⁵ for rank one. Opposite archimedean inequalities come from the two degree-seven Sylvester Bézout identities: cofactors are bounded by 7! times the seventh power of the coefficient ceiling. The raw duplication gcd divides the resultant, which cancels from the lower archimedean bound. The one-step difference h(2P)−4h(P) therefore lies between −470 and 65 at rank two, and between −580 and 81 at rank one. In particular ĥ(P)<log Z+11 or log Z+14 on the respective eligible region.

Repeated exact doublings enclose the height of each basis point and of its pairwise sums. Polarization produces endpoint intervals for the entries of the canonical Gram matrix. The solver certifies a positive lower eigenvalue by testing strict positivity of both leading principal minors of the symmetric rank-two matrix after subtraction of a scalar, or the unique diagonal for rank one. All integer divisions used for enclosures round outward. This gives ĥ(P)≥λ M², where M is the largest absolute free coefficient.

The David elliptic-logarithm reduction uses the appendix of Stroeker and Tzanakis, with the normalization previously checked in [AllOrigins21840f.md](../AllOrigins21840f.md). All 6097 rank-two inputs have raw q≤5703125, q/(q−p)≤390625, and basis-abscissa numerator and denominator of at most 26 decimal digits. In this range one may take each archimedean height parameter at most 400 and log B bounded by log(3M)+400. The standard rank-two expression gives M<10¹⁷⁵. For rank one use the same bound when q/(q−p)≤10⁶ and the basis abscissa has at most 73 digits in numerator and denominator. For the remaining rank-one records use parameters 1000 and the bound M<10⁴⁴⁰. The full rank-one catalog has q≤337641472, q/(q−p)≤19140625 and at most 186 decimal digits in the basis abscissa. The real/imaginary period ratio is bounded by (q/(q−p))^(1/4) using the arithmetic-geometric mean. The explicit constant in the rank-two linear form is less than 10¹⁰⁰ at these parameter choices. These bounds are deliberately loose. The enclosures for the actual eligible points are much smaller.

Write τ for the torsion exponent. Doubling a basis vector Gᵢ puts it on the real identity component. The raw real period is ω=2 R_F(q,0,q−p). For u=x(2Gᵢ), its absolute logarithm is R_F(u,u−p,u−q). The sign of its ordinate supplies the signed period ratio θᵢ. Then τP is a sum of (τ/2)mᵢ times the doubled basis points. For a nonzero free word, a lower period-distance bound H/C yields Z≤q+(τ C/(ωH))². The rank-two calculation checks ω>10⁻³ and the rank-one calculation checks ω>10⁻⁴ directly on each row.

At rank two, take H=10¹⁸⁰ and C=10⁵⁵⁰, 10⁵⁵⁸ or 10⁵⁶⁸ as required. Rank one takes H=10¹⁸⁰ or 10⁴⁴⁵, with matching scales. The per-row height bound after this stage must certify (τ/2)M<10⁴ before the next stage uses H=10⁴. Carlson duplication, positive Taylor error, determinant ±1 and integer Gram determinants certify each lattice bound independently of the floating-point basis proposals. If r is the rank, a putative period distance below H/C would give a nonzero lattice vector of squared norm below (r+(r+1)²)H², which the exact certificate excludes.

Every remaining signed word is represented up to global negation, and all four two-torsion translates together with representatives for the full torsion quotient are included. A further per-word comparison uses outward-rounded signed angles and the full Gram matrix. Exact rational projective addition and the branch-coordinate involutions recover each surviving abscissa. The general verifier recovered 622 eligible abscissas on these 51 equations from 109191 words, including 11565 exact group computations. A prior independent affine-group execution with a different finite box recovered the same 622 eligible abscissas and all 81 square incidences.

## Terminal divisors and input verification

In the coprime root chart, let k=(N/D)/O at a rational origin O>q'. Then e=N−p'Dk is a positive divisor of N(N−p'D), by the integrality of k(N−p'D)/e. Enumerate every such divisor, recover k, enforce both integral ratios and compute the gcd of all three ratios minus one. This recovers the primitive input and its primitive coefficients. Recursively certified factorizations and exact square roots give 630631 divisors, 841 possible quotients, 103 integral ratio triples and 81 square incidences. The public 21840f2 five-input example is a useful independent control for the at-least-five catalog entrypoint.

The arithmetic data are from [John Cremona's ecdata](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01). [The rank-two linear-form reference](https://www.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf) gives the height and period conventions.
