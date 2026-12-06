# All positive inputs on the split Edwards quotient at 107/363

The quotient model is (Y²=Z(Z−321)(Z−1089)). Across its full rational isogeny class, allowing every rational origin that gives a primitive positive coefficient triple, precisely one triple admits a positive integral input.

| Coefficients | Positive input | Positive ordinate |
| --- | ---: | ---: |
| 8, 11, 107 | 1 | 108 |
| 8, 11, 107 | 105 | 104516 |
| 8, 11, 107 | 334 | 592515 |

The six-inputs Edwards search supplied the parameter, its three Edwards indices 3, 5 and 99, the two reduced generators, and the three positive inputs. This computation proves completeness on the rational isogeny class independently of the search radius. The rational-origin coordinates on the normalized curve with root parameters 0,107,363 are 1177/3. On the monic model the origin is (1177,9416).

## The rational group

The free basis on the monic curve consists of (121,4840) and (33,−3168). Full rational two-descent at 2,3,11,107 gives upper rank two. The duplication-height Gram bounds are, in thousandths, [949,970] and [375,397] on the diagonal and [177,210] off the diagonal. The least eigenvalue exceeds 0.299. The orders at good primes 5,7,13 are 8,12,16, which bound rational torsion by the four visible points. Each prime-primary part may be tested at a distinct good characteristic. The exact halving test checks the three nonzero proposed coefficient classes modulo two against all four torsion shifts.

For the remaining possible odd generating index, we show every nontorsion point has canonical height greater than 0.08, with the normalization ĥ(P)=½ lim 4⁻ⁿ h(x(2ⁿP)). At odd primes 11,107 only one pair of roots collides, to depths two and one respectively. The local component group has order dividing four, and after multiplying by four no odd common factor occurs in homogeneous duplication there. At 3 write p=321, q=1089, so the three depths are 1,2,1. For v₃(x)=1 the square-product condition gives v₃(x−p)≥2, and for v₃(x)=2 it gives v₃(x−q)≥3. In either case, or when v₃(x)≥3, the duplication formula (x²−pq)²/[4x(x−p)(x−q)] shows v₃(x(2P))≤0. With v₃(x)≤0 the homogeneous duplication numerator is a unit. These statements also apply at all later doubles.

At 2 translate the colliding roots so the monic model has roots 0,A,B with v₂(A)=8, B odd. For primitive X,D an odd X or even D gives an odd numerator. Otherwise set t=v₂(X)>0. For t≠4 the numerator valuation is at most 16. For t=4 the denominator has valuation 2+t+t=10. A translation by an integer preserves the homogeneous common factor. The local loss per duplication at 2 is thus at most 16 log 2. On the identity component x≥1089, the archimedean factor relative to the fourth power of the homogeneous max norm is at least (768/1089)². Applying the height limits at 4P gives

    ĥ(P) ≥ [½ log 1089 − ⅓ log(1089/768) − (8/3) log 2]/16
          > (log 2)/8 > 0.08.

For a rank-two lattice of minimum squared length μ its covolume is at least πμ/4, by disjoint equal open disks. The generating index is therefore smaller than 4√(.970·.397)/(3·.08)<11. The three remaining odd possibilities 3,5,7 are excluded by two linearly independent elliptic reduction rows each. The auxiliary primes are (7,29), (73,103) and (163,179). The verifier counts the finite groups directly and rebuilds the rows.

None of the three rational two-isogenous quotients is split. Their criteria are the three products of root differences: 321·1089 and 1089·768 are nonsquares and 321·(321−1089)<0. Every nonsplit two-neighbor has only the dual outgoing rational two-edge. A rational prime-to-two isogeny of prime order ℓ on a split curve produces a rational cyclic isogeny of degree 4ℓ in its class by adjoining two compatible rational two-edges, as in the 53/845 proof. The rational cyclic-isogeny classification leaves only ℓ=3. At the good prime 5 the trace is −2 and its characteristic discriminant −16 is 2 modulo 3. This excludes the rational three-edge. After dividing a general isogeny by its multiplication factors, these checks leave one split vertex.

## Rational origins and integral inputs

Apply the explicit elliptic-logarithm bound and real logarithm interval method of the record all-height certificates. This smaller rank-two instance satisfies the same model, generator-height, modular-parameter and Gram-eigenvalue envelopes, and the explicit David constants for at most three generators used there. The loose initial coefficient bound 10¹²⁰ suffices. The integer lattice certificates at scales 10³⁷¹ and 10¹⁷ bound both coefficient magnitudes first by 62 and then by 15. Each exact Gram determinant test uses the full unimodular change of lattice. Projecting the lower quadratic form to each coefficient prefix gives 214 height-admissible words up to overall sign. The real log distance leaves 42 words for exact elliptic addition with all rational torsion.

There are nine distinct normalized destination abscissas satisfying the necessary real and homogeneous-height inequalities. For each Z=N/D the normalized origin is Z/j for an integer j≥2 with 363Dj<N. Write that origin in lowest terms as h/k and put L=lcm(h,h−107k,h−363k). The unique primitive candidate is (L/h,L/(h−107k),L/(h−363k)), with input (Nk−hD)/(DL). Exact divisibility, rational origin and positive ordinate squares over all 4,199 ratios give precisely the table above. The attached data retain the free group word and torsion translate for each accepted input.

Run `node verify-edwards-107-363.mjs` from this directory. The verifier reconstructs the height interval and real-logarithm computation, finite reductions, destination abscissas, origin ratios and individual ordinates.
