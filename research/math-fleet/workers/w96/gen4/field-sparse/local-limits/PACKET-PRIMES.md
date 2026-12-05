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

## Rigidity over an arbitrary field

Let F be any field, with nonzero A,G and arbitrary B in F. Interpret every nonnegative integer x as its canonical image in F. Suppose selected input marks have pairwise distinct labels Ax+B and satisfy Gˣ=Ax+B. For H10, a score of at least 925 forces this model to be the archived graph over a copy of the field of 1,039 elements. The corresponding H15 threshold is 32,044 and its prime subfield has 33,287 elements. Neither the characteristic of F nor the multiplicative order of G is assumed. Consequently the optimum scores and the global 33/241 replacement guarantees hold for this enlarged class.

Write t=B/A. Balanced triples again give their linear equations, with coefficients interpreted in F. Above either threshold, there are at least two intact rows, and their nonzero integer determinant excludes characteristic zero. In positive characteristic p, at most p distinct affine labels can come from integers. Thus p is at least the score. The preceding repeated-divisor argument forces p to equal the archived prime. The slope of each individual six-mark row is nonzero modulo this prime, and its equation holds at the archived rotation. Any intact row therefore fixes t to that rotation in the prime subfield.

For any two selected marks x,y, the ratio Gˣ/Gʸ=(x+t)/(y+t) belongs to the multiplicative group of the prime subfield. Thus G^(p−1) raised to the integer difference x−y equals one. Its multiplicative order divides the gcd of all differences within any intact row. Those row gcds are positive and their only possible prime factors are 2 and 3. If the order were greater than one, all selected marks would consequently lie in a single residue class modulo 2 or 3. The actual largest class sizes modulo 2 and 3 are 521 and 346 in H10, and 16,406 and 11,040 in H15. These are below the thresholds. Hence G^(p−1)=1. This polynomial has all its p−1 roots in the prime subfield, so G belongs to it. Using one mark similarly puts A and B in the prime subfield. The order of G is at least the number of distinct selected labels and exceeds (p−1)/2, which forces G to be primitive. The fixed-prime uniqueness proof now applies. The verifier checks every row slope and gcd, both rotations, and all four residue-class maxima.
