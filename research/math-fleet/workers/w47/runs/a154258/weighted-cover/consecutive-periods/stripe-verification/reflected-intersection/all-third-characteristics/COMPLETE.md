# A three-characteristic obstruction cannot contain both 41 and 107

For a prime p write T_p for its exact Fibonacci state period and d_p=T_p/gcd(T_p,6). Regular means that d_p is 1, a power of two, an odd prime power, or twice an odd prime power. Assign one arbitrary forbidden shift residue to each prime in a finite family.

**Theorem.** On either input parity, arbitrarily many regular prime characteristics together with 41, 107, and any one further odd prime p leave an admissible shift F_s+F_t² outside every assigned residue. The progression of such indices includes s,t>1. The residue of the third prime, its period and its size are unrestricted. In particular, any full modular cover with exactly three genuinely exceptional characteristics omits at least one of 41 and 107.

Consequently every arithmetic progression whose odd prime divisors consist of regular characteristics, 41, 107, and at most one further exception contains infinitely many integers P+F_s+F_t² with P prime. Choose the escaping shift against the progression's residues at these primes, taking the prescribed parity if its modulus is even. Dirichlet's theorem supplies infinitely many primes in the reduced residual progression. This theorem concerns the modular obstruction for A154258; the original universal prime-representation assertion is still open.

## Restricting the third order

Use the preceding proof in stripe-verification/reflected-intersection/ at 084b472ce35657332818f7632268514050d1969f, and the all-three-exception support theorem THREE-EXCEPTION-SEVEN.md. The first ensures a surviving binary label with at least two ternary first-digit pairs outside the 107 stripe and at least three quinary first-digit pairs outside 41. The corresponding primary masses are strictly greater than 1/9 and 2/25. The second restricts the exceptional orders in any three-exception cover to prime divisors 2,3,5. The reflection proof excludes 15 dividing d_p. The separate ternary and quinary fiber bounds exclude 9 or 25 dividing d_p. A genuinely exceptional third prime must therefore have d_p=2^a q, where q is 3 or 5 and a≥2.

Call a raw binary label good if it passes the stated two and three first-digit bounds. A fresh dyadic prefix audit shows that the absolute surviving binary mass on the good labels is strictly greater than 1/128, uniformly in all small residue assignments and both parities. For the coarse signature test, compare the possible discarded mass plus 1/128 to the lower full-signature mass. For the eight-field restricted test, add 32 to the 584/580 positivity thresholds on the 4096-point grid. For the 21-field restricted test add 2048 to 28434/28437 on the 262144-point grid. All 78 even and 13 odd terminal mask/signature pairs pass. The minimum terminal 21-field floors are 30644 and 32608 respectively. All tail allowances are absolute and inherited from the pinned dyadic repair.

For q=3 choose two distinct surviving ternary first digits outside 107. For q=5 choose two suitable distinct surviving quinary pairs outside 41. There are at least three quinary pairs and any given pair has at most one inverse under coordinatewise inversion of the q-primary factors, so two can be chosen whose q-component products are not simultaneously one. In the ternary case this last property holds automatically by the admissible phase congruence in the preceding proof. Fix all non-binary coordinates except these two alternatives. The two translates in the remaining binary torus parameters meet in at most four geometric points. Reflection interchanges the two curves and carries their intersection in the binary subgroup into its complement: both q-components would otherwise have to cancel. Therefore at most **two binary image pairs in any good label** can be compatible with a full cover by the third row. This argument uses only independently chosen regular survivors on each primary coordinate.

Here v₂(T_p)=a+1≥3, and the Binet eigenvalue α has the same 2-adic order as the state period since the eigenvalues are α and −α⁻¹. When s=2h+12i,t=2g+12j, the binary parts of α^s and α^(2t) vary with periods 2^(a−1) in i and 2^(a−2) in j. For a≥3 a prescribed raw binary label fixes i,j modulo 2, leaving N=2^(2a−5) equally weighted binary image pairs within it. For a≥7 we have 2/N≤1/256. This contradicts the >1/128 mass on the combined good labels even if all 64 labels were good.

For a=6 or 5 let m be the number of good labels admitting at least one binary lift after the three prescribed residues at 3,7,23. The mass of good binary survivors under the at-most-two image constraint is bounded above by m/(32N): there are 64 equal labels and the contribution in each is at most 2/N. Run the same dyadic tests with this assignment-dependent target. At a=6 there are 39 even and 12 odd terminal cases, all positive beyond the target. At a=5 there are 190 even and 20 odd; five even cases remain after the first pass. They account for 50 equally weighted low-residue combinations. All five have the same discarded-label mask 3458989690369277952. Exact inverse enumeration finds only the ternary alternatives (r107,r17,r19)=(33,1,4) and (33,16,1), and five quinary alternatives (r41,n mod55)=(24,12),(15,20),(24,31),(24,34),(15,53).

On the full 81² ternary phase grid remove the actual two low regular residues and the actual 107 stripe, branch on fields 53 and 109, and deduct the maximum remaining marginal for each later field in the 14-field prefix. Apply the absolute ternary suffix from the preceding proof. All 128 cases (two prescriptions in each of 64 binary labels) retain at least two ternary first-digit pairs. Their joint discarded-label mask is therefore just the previous quinary mask 3458975671595827200. The five updated 21-field thresholds are 34066,34578,34578,33554,34578. Direct marginal floors 44016,42580,42504,40040,42580 all exceed them. Thus a≤4.

## The six normalized orders

Compute G(d)=gcd(F_(6d),F_(6d+1)−1). For each prime divisor l of d, remove all prime powers in common with G(d/l) by repeated gcd division until coprime. A characteristic remains exactly when its normalized period equals d, since T_p divides 6d exactly when d_p divides d. This procedure gives the following complete products. Every listed prime is below 2⁵³ and is verified by integer trial division through its square root.

| d | Complete normalized-period support |
| ---: | --- |
| 12 | 107 |
| 20 | 41, 2521 |
| 24 | 103681 |
| 40 | 241, 2161, 20641 |
| 48 | 10749957121 |
| 80 | 1601, 3041, 23735900452321 |

The two already assigned primes are counted once, leaving nine genuine third candidates. For each candidate and raw binary subtype enumerate all q² combinations of (i mod q,j mod q) by CRT. Tabulate the set of first-digit pairs on which its forbidden shift residue r can hit. In a good label the new row must hit at least two digits for q=3 or three digits for q=5. Thus if the fraction of binary subtypes where it hits that many is ≤1/128 over all phases, the new row cannot cover the >1/128 good surviving mass. This immediately removes 2521,20641,10749957121,1601,3041,23735900452321, and all but the recorded high-incidence residues of the remaining three primes.

## Taking the actual union of prime constraints

The three remaining prime characteristics are 241 and 2161 (q=5) and 103681 (q=3). Their 128 subtypes per parity correspond to the 16 eligible (h,g) and i modulo 4, j modulo 2. There are 100 high-incidence (p,r) pairs on the even parity, 24 on the odd. For the affected coordinate only one digit must remain outside both the original stripe and the additional prime's exact forbidden mask. Intersect their union with the digits allowed by the fixed 17,19 residues for q=3, or the fixed 5,11 residues for q=5. Subtract this exact union size from the established conditional survivor support. The other primary coordinate need only retain one digit outside its original stripe. No further exceptional restriction couples those two coordinates once the binary subtype is fixed.

Aggregate identical pairs of the two 64-bit discarded masks with exact assignment multiplicity. At each of the 483 dyadic low signatures, count the maximum mass of discarded subtypes after the low 3,7,23 exclusions in units of 1/256. The native C++ and independent JavaScript implementations both give the following results. The lower full-signature bound is strictly greater than (b−1)/256, where b is the inherited integer signature table.

| Input parity | (p,r) rows | Unique mask pairs | Weighted assignments certified | Minimum b minus discarded count |
| --- | ---: | ---: | ---: | ---: |
| Even | 100 | 1318 | 3,764,263,156,500 | 12 |
| Odd | 24 | 43 | 903,423,157,560 | 14 |

Every entry passes this coarse test. Since each high-incidence prime and residue has been included and the counts equal 37,642,631,565 times the number of (p,r) rows, the six normalized orders are exhausted.

## Replay

Extract candidate-replay.tar.gz, then run `sh replay.sh`. The archive contains the pinned ternary and dyadic input catalogues, Node and C/C++ source, the restricted binary and ternary results, the independent characteristic verification, and an integer ledger check. The complete finite projection, prime-factor products and final two counts are verified by executable arithmetic. The parent reflection lemmas were kernel-checked in Lean 4.33.1; this follow-on proof uses those lemmas and these additional computations. It is not an upstream Lean solution of A154258.
