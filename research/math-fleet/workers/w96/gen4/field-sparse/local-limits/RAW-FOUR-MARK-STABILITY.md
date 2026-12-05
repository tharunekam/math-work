# Stability when every integer lift counts

Both arbitrary-field stability guarantees also hold when every input mark satisfying Gˣ=Ax+B contributes to the score, even when several input marks have the same field label. Here A is nonzero. The archived graphs have 992 raw H10 marks and 32,528 raw H15 marks. Every competitor scores at most 821 and 25,467, respectively. Hence the maximizing equations survive 85 arbitrary input replacements in H10 or 3,530 in H15. The precise raw second-best scores over all fields have not been determined.

This proof uses the same 209 and 7,480 four-mark identities as the [distinct-label certificates](FOUR-MARK-STABILITY.md). Put L=n−r, equal to 816 and 25,289 for the two packets. An intact row always implies d(at+b)=0, where t=B/A. Over characteristic zero d stays nonzero. In this case every pair determinant within a block is nonzero and at most one row per block survives.

## Positive characteristics

For any prime p, call a row unconstrained if p divides d or if p divides both coefficients a,b. Let U count these rows. Every other row with nonzero slope imposes the single root t=−b/a in the prime field. A zero slope and nonzero intercept excludes the row. If H is the largest root multiplicity, the raw score is at most L+U+H. This argument allows arbitrary extension fields.

For p>L different from the baseline, every prime dividing any normalization factor of a linear form has already been checked to be at most L or to equal the baseline. If at most one d vanishes, the original block calculation loses at most one row. Thus it gives 821 or 25,467. Factoring all differences detects exactly 10 and 101 other primes above L, respectively. Direct root histograms and, when needed, the next test handle those primes. The checker also visits all 141 and 2,788 primes up to L.

If a nonzero G has score above L+U, some informative row survives, so t lies in the prime field. The gcd of the differences of all selected marks is one. Indeed, an intact row exists, and a prime divisor of that gcd would be among the checked prime divisors for its four marks. The entire packet has at most 521 or 16,406 marks in any corresponding single residue class, already below L. For all selected x,y the ratio Gˣ/Gʸ=(x+t)/(y+t) is in the nonzero prime field. Bézout and the roots of X^(p−1)−1 now give G in that same field. Marks in each exponent class modulo p−1 must then have one common residue modulo p. A direct upper bound is obtained by taking the largest residue class within each exponent column and summing. Together these facts bound the score by the maximum of L+U and this column sum.

## Coprime pairs of differences

For the remaining small characteristics, group the integer marks by residue modulo p. Within each class choose disjoint pairs. Each pair has positive gap divisible by p. Pair two such pairs whose gaps have relatively prime cofactors after removing all powers of p. This produces four distinct input indices.

If all four are selected and G≠0, equality of labels within each original pair implies that both gap powers of G equal one. Its finite multiplicative order divides their gcd, a power of p. In characteristic p the only such root of unity is one, since X^(p^h)−1=(X−1)^(p^h). For G different from one, each disjoint quartet therefore costs at least one input mark. For G=1 the affine equation puts every selected mark in one residue class; the checker measures its size directly.

The resulting 16 small-characteristic checks in H10 use between 247 and 256 disjoint quartets each. The 13 checks in H15 use between 8,186 and 8,192 each. The search choices only construct disjoint pairs and verify their integer gcds. The numerical conclusions follow from the pair constraints for the arrays actually produced.

At the baseline prime every raw slope and row difference is nonzero in the archived field. A score above the competitor bound fixes t to the baseline rotation. The preceding descent puts G in the prime field. On the original distinct-label baseline subset, each exponent column occurs at most once. A different exponential with this same shift can coincide in at most half the p−1 columns, by the power equation in the cyclic group. A different coefficient at the same exponent gives no coincidence. Adding every input mark outside that baseline subset still falls below the competitor bound. [Fixed-prime comparison](PACKET-OPTIMALITY.md)

The degenerate G=0 case can be included. Apart from a possible mark zero, all its selected marks have the same integer residue in positive characteristic. If there were more than L such positive marks, some entire four-mark row would lie in that residue. The prime would occur among the checked divisors of the row gcd, making the single-residue bound smaller than L. In characteristic zero the affine equation allows at most one positive mark.

To reproduce the exact finite calculations, run the following command with the same two authenticated input packets used in the companion note.

    python3 check_raw_four_mark.py H10.json H15.json four-mark-identities.json

[Exact verifier](check_raw_four_mark.py) · [Characteristic checks and quartet counts](raw-four-mark-results.json) · [Original raw optimality proof](PACKET-PRIMES.md)

The accompanying Lean draft expresses the characteristic-power gcd argument and its reduction from two equal affine labels. Its pinned compiler receipt is pending. [Quartet proof draft](W96CharacteristicQuartet.lean)
