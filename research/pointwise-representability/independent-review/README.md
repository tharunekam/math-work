# Independent review of the primitive offset bounds

## The sharp 59/100 slack

The proof establishes the strict bound for every integer n ≥ 2. Its limit superior is sharp even on represented inputs congruent to 7 modulo 8.

For the universal bound, taking T = n − 1 leaves space for the other term to be 1, including at n = 2. If the largest available first term is 4·9ᵇ, it exceeds 4T/9. Otherwise the odd first term exceeds T/4. The largest second term exceeds 4T/25 because 25/4 is the largest consecutive ratio. When both maxima are below 41T/100, they fit together and the first term is odd. These cases give 100F(n) > 41(n − 1).

For sharpness, let A = 2·3ᵇ and B = 5ᵏ. The rotation by log(3)/log(5) is irrational by unique factorization. Pigeonholing gives a nonzero signed step arbitrarily close to an integer. The multiples of that step through the last point before one complete turn leave gaps no longer than the step size. These points are positive multiples of the original rotation, in clockwise or anticlockwise order. Translating to each tail gives unbounded b such that b·log(3)/log(5) + log(2)/log(5) approaches integers k. Hence A/B tends to 1 and both exponents grow without bound.

The odd integer x immediately below min(A,B) differs from that minimum by at most 2. Thus n = x² + 6 is eventually below A² and B² and asymptotic to each. The restricted roots 1,1 and free roots 2,x give a representation. The two preceding terms A²/4 and 4B²/25 fit together for sufficiently large pairs. Their sum is the maximum because each side is individually maximal. Its ratio to n approaches 41/100. This bounds the two free squares from below in every representation on those inputs. The maximizing offset itself can leave a remainder that fails the sum-of-two-squares test.

An independent ordered search reproduced the six examples, including the exact slack fraction 53,371,569,170,514 / 91,507,150,687,975 at b = 14, k = 10. The strict bound also passed for every n from 2 through 250,000.

## The sharp 14,818 interval

For the actual remainder t = n − S, the pure shape requires t ≡ 5 modulo 8. Either mixed shape requires t ≡ 2 modulo 8. Multiplication by 2 preserves the exponents of all inert primes, so the mixed remainder and its half have the same sum-of-two-squares status.

The residue lists include every exponent. The powers of 9 have one transient value, 1, before the cycle because 3 divides M. The powers of 25 are periodic from the first term. I checked that 25⁴⁹⁵ ≡ 1 and 9⁴⁹⁶ ≡ 9 modulo M. Dividing 495 by any of its prime divisors breaks the respective periods. The Cartesian products of the two power lists therefore give the full sets of offset residues.

For any eligible failing gap t, every marked class has a genuine witness n = S + t. This construction ensures feasibility and the required residue modulo 8. Conversely a failed offset marks its own input class. Processing gaps in increasing order consequently gives the exact optimum.

A separate C++ census used modular exponentiation, a direct table of sums of two squares, and an integer array indexed by class. It reproduced all 688 nonempty entries of the earliest-failure distribution and all 3,129,357 classes. The unique maximum is 14,818 in class 1,783,397. The next highest first failure is 13,301 in one class. I also checked the 64 eligible winning-class gaps through the endpoint, the three class-zero raw thresholds of 6,077, 5,546 and 16,274, all five explicit positive or failing witness inputs in the two receipts, and the shift of d by 495 modulo both M and 8.

The guaranteed range is t ≤ 14,817. The failing offset at 14,818 concerns that specified pair of restricted roots. Other pairs at the same input can still give representations. Using this interval at a given input requires a feasible offset inside it.

## Reproduction

Compile the independent census with `c++ -O2 -std=c++17 review_classes.cpp` and write its output to `class-results.txt`. Running `replay.py` beside that file and with the two original result directories as siblings reproduces `checks.json`. The complete earliest-failure distribution has SHA-256 `b4a4674966ea78f23017664517dd335c70d863d90546e17d1a1c38332d3bbc31`.

This review verifies the paper arguments and their finite computations. A Lean receipt for an individual threshold or residue class covers the theorem named in that receipt.
