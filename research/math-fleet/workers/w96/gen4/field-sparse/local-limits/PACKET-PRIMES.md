# The global optimum for each fixed W96 packet

For the archived H10 integer list, over **every prime** and every unit-affine Ruzsa graph with one lift per field label, the minimum number of exceptional marks is **34**. The unique optimizing modular graph uses the prime 1,039. For the archived H15 list, the global minimum is **242** and the unique optimizing graph uses the prime 33,287. Different parameter or lift presentations of the same modular graph are possible. These are statements about the two given sets of integers.

| Input | Total marks | Optimum regular count | Optimal prime | Disjoint groups | Distinct certificate marks |
| --- | ---: | ---: | ---: | ---: | ---: |
| H10 | 1,025 | 991 | 1,039 | 35 | 630 |
| H15 | 32,769 | 32,527 | 33,287 | 243 | 4,374 |

The best graphs contain 992 and 32,528 of the actual integer marks before restricting the number of lifts. Each loses one repeated label. The remaining 33 and 241 integer marks lie off the respective best modular graphs. At the optimal primes, the next-best graph scores are exactly 333 and 2,973. Those runner-up values compare graphs at their respective fixed primes. [Fixed-prime optimum, runner-up and prior work on Welch-array correlations](PACKET-OPTIMALITY.md)

## How equal triple sums determine the prime

Suppose a,b,c and d,e,f belong to the same affine exponential graph. Write v for its unit inverse multiplier and t for its integer rotation. Its defining equality in the field sends v(x+t) to g raised to v(x+t). If a+b+c=d+e+f, then the products of the three exponentials agree. Cancel the nonzero factor v³ to obtain

    (a+t)(b+t)(c+t) = (d+t)(e+t)(f+t) (mod p).

The cubic and quadratic terms cancel. Write A=ab+ac+bc−de−df−ef and B=abc−def. Each balanced pair of triples gives A t+B=0 modulo p. For two such relations indexed by i,j, the prime divides AᵢBⱼ−AⱼBᵢ. With three relations the prime divides the integer gcd of all three determinants. This deduction works for any prime, multiplier, rotation and generator for which the selected integers are regular. It needs no Sidon assumption.

Each certificate group comprises three balanced pairs of triples on 18 distinct input indices. The H10 determinant gcd is 1039 times an integer between 2 and 348 in every one of its 35 groups. The H15 gcd is 33287 times an integer between 2 and 6048 in all 243 groups. No factoring of large determinants is required. [Explicit input-index groups](packet-prime-certificate.json)

A challenger for H10's optimum covers at least 991 marks and therefore uses p−1≥991 distinct-label capacity. With at most 34 exceptions and 35 disjoint groups, it covers every mark in at least one group. A prime p>991 dividing 1039 times a positive integer at most 348 must equal 1039. For H15 there are at most 242 exceptions, p>32527 and 243 disjoint groups. The same argument with cofactor at most 6048 forces p=33287. The fixed-prime classifications then identify the unique optimizing modular graph in each case.

The verifier authenticates both raw integer files by SHA-256, checks all input bounds and disjointness, reconstructs the equal-sum relations, and computes the determinant gcds with integer arithmetic. A second reader independently evaluated the two cubic products at 0, 1, −2, 2, 3 and 41 to recover and check the same linear forms, all indices and both cofactor ranges. The deterministic search is optional. Replay the certificate with `python3 check_packet_primes.py INPUT_H10.json INPUT_H15.json packet-prime-certificate.json`. [Verifier and certificate generator](check_packet_primes.py)

The private Lean module `W96TripleFingerprint` derives the same integer divisibility from the existing affine-field decoder interface. Its pinned compiler and declaration-axiom check is pending. [Lean source](../../../../../../lefttosolve/Erdos1191.erdos_1191.parts.i/w96/gen4/field-fingerprint/W96TripleFingerprint.lean)

## Stability when the prime may change

A graph over any **different** prime covers at most 924 of the H10 marks or 32,043 of the H15 marks. Together with the fixed-prime runner-up scores, this gives a uniform error tolerance. The same globally optimal modular graph remains the unique optimizer after any 33 mark replacements in H10 or 241 in H15.

To verify these bounds, use the 105 or 729 pairwise disjoint six-mark relations already present in the certificate. Denote this number by R, the input size by N, and set B=N−R. A prime at most B has fewer than B available labels. At a different prime p>B, choose the earliest surviving relation. For every later surviving relation, p must divide its determinant against this first one. The replay divides the two coefficients in each relation by their integer gcd after certifying that every removed prime is at most B or equals the baseline prime. It computes every pair determinant, checks it is nonzero and removes its baseline prime factors.

For each earliest index it next counts repeated prime divisors in the list of later determinants by gcd and lcm. A prime occurs in at least k entries after a new value v precisely when it was already present at least k times, or it previously occurred at least k−1 times and divides v. In descending order this updates the support at level k by taking its union with the intersection of the previous level and v. At H10 the support for four later rows contains no prime greater than 920. At H15 the support for three later rows contains no prime greater than 32,040. Therefore at most four or three disjoint rows respectively can survive at a competing prime above B. Each missing row costs a different input mark, so the score is at most N−R+4 or N−R+3. The computation checks 5,460 and 265,356 pair determinants. Run the same verifier with `--robust` to replay this additional certificate.

A single replacement changes each graph's score by at most one. The difference between its score and the baseline score changes by at most two. Across all primes the original gaps are at least 991−924=67 and 32,527−32,043=484, which give the stated substitution radii.
