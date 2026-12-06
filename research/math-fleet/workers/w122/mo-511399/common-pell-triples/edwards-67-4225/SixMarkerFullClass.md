# The full split class of the six-marker Edwards quotient at d=67/4225

The Edwards source supplies six positive integer indices 8, 10, 13, 17, 26 and 65. On the split quotient

    E: Y²=Z(Z−67)(Z−4225)

their positive-ordinate images have Z=4225/k². The full rational group of E has torsion E[2] and free basis G₁=(4225/64,266175/512), G₂=(169/4,16731/8), G₃=(4225/289,8821800/4913). No point of this group gives a positive integer input for any rational-origin chart with three positive integral coefficients. E is the only full-split rational isomorphism class in its isogeny class. Thus this example provides six genuine Edwards source marks and exhaustively zero target inputs on its split class.

| Edwards k | Z | Y | Group expression, with T=(4225,0) |
|---:|---:|---:|---|
| 8 | 4225/64 | 266175/512 | G₁ |
| 10 | 169/4 | 16731/8 | G₂ |
| 13 | 25 | 2100 | T−G₂ |
| 17 | 4225/289 | 8821800/4913 | G₃ |
| 26 | 25/4 | 10125/8 | T+G₁+G₂−G₃ |
| 65 | 1 | 528 | T−G₁ |

## Rank and saturation

Full two-descent at 2,3,5,7,11,13,67 gives rank at most three. Directed interval height arithmetic gives smallest eigenvalue at least 0.582 for the Gram matrix of the three points. Rational halving tests on every nonzero mod-two combination with every rational two-torsion translate prove 2-saturation. Point counts at 17,19,23,29,31,37,41 are 24,24,32,40,40,40,36, with gcd four. Good reduction at these odd primes bounds rational torsion, and the three branch points give all of E[2].

Here is a uniform lower bound for the canonical height of any rational non-torsion point R. At the odd bad primes the roots have a single collision of depth one at 7,11,67, depth two at 5,13 and depth three at 3. For collision depth s, let t be the truncated distance valuation to either colliding root, truncated to [0,s]. Doubling sends t to min(2t,2s−2t); the common valuation of the homogeneous abscissa duplication forms is 2t. The discounted sum is t(2s−t)/(2s), as follows by substitution in the doubling recurrence. The odd-prime computation is developed in the [rank-three saturation certificate](../../projective-grids/record-quotients/). For 4R, t is divisible by gcd(4,2s). Consequently all the odd corrections vanish except possibly at 3, where the discounted common valuation is at most 4/3.

At 2 shift the colliding root 67 to zero. The two differences have valuations 0 and 1. In the numerator (X²−AB D²)² of duplication this gives valuation at most two for any primitive X,D. Thus the total discounted 2-adic valuation is at most 2/3. For 4R and its doubles the real abscissa is at least q=4225. The archimedean numerator before normalization is at least (1−67/q)² times the fourth power of its input numerator. In the canonical height convention using half the abscissa height this proves

    16 ĥ(R) ≥ ½ log 4225 − ⅓ log(4225/4158) − ⅓ log 2 − ⅔ log 3
            > 4 log 2 > 8/3.

Thus the squared minimum length in the full Mordell–Weil lattice is greater than 1/6. The certified upper diagonal bounds 1.913,1.220,2.983 give the index bound by sphere packing and Hadamard's inequality. Indeed the ball of radius half the minimum length embeds up to measure zero in the full-lattice torus, giving index squared below 4·1.913·1.220·2.983·6³<78². The index is therefore at most 77. For all twenty odd primes from 3 through 73 inclusive, sixty auxiliary reduction witnesses exclude every nonzero coefficient direction. The largest auxiliary prime is 3169. The verifier independently counts every finite group and reconstructs the reduction rows.

## Origins and the split isogeny class

The all-height Carlson and lattice-reduction calculation bounds the maximum free coefficient first by 55 and then by 15. It checks 14,896 words up to sign, prunes 14,830 by the rigorous height comparison, and tests 263 remaining finite translated coordinates. Only Z=283075 survives the destination bounds. Its 65 possible positive origin ratios all fail the remaining integral conditions. This checks all positive inputs, including arbitrarily large inputs and arbitrary rational origins. [All-height enumeration](../../projective-grids/record-quotients/verify-rank-three-subgroup-all-heights.mjs)

None of the three degree-two quotients is full split. The products 67·4225 and 4225·4158 are nonsquares, and 67·(67−4225) is negative. A nonsplit neighbor has only its rational dual two-isogeny. An odd prime isogeny together with full rational two-torsion would supply a rational cyclic isogeny of degree four times that prime on a nearby vertex. The rational cyclic-isogeny classification leaves only three as a possible odd prime. The curve over 𝔽₂₃ has 32 points and trace −8, whose characteristic discriminant is a nonsquare modulo three. This excludes a rational three-isogeny and completes the class. [Rational cyclic isogeny classification, Theorem 1.1](https://par.nsf.gov/servlets/purl/10563321)

Run `node verify-six-marker-full-class.mjs`. The JSON file contains the exact destination and saturation witnesses. The verifier uses the pinned repository’s existing full two-descent, two-isogeny, halving, height and unrestricted origin routines.
