# Uniform signed masks and dyadic rays for MO 489584

This paper result concerns the first nonbinary denomination. The full classification remains open. The cone theorem in the archived SHARP_SPARSE_CONE.md has slope 7/64 and requires a room margin of 3B/64. Its height-three companion states the rank-step lemma used below.

## A cyclic-interval construction

Let 0<u<2^l=U have p ones among l binary positions, and q=l−p zeroes. There exists a cyclic interval I of q positions containing k≤floor(pq/l) ones. Across all l translates, the total number of ones in these intervals is pq. Its complement J contains exactly k zeroes, since precisely q−k of the q zeroes belong to I.

Write J as the union of at most two ordinary intervals [a,b] in positions 0,...,l−1. Use a positive power for each one in I and a negative power for each zero in J. Add +2^(b+1)−2^a for each component of J. The correction is the sum of all powers in that component. The resulting sums P and N satisfy u=P−N and each uses at most floor(pq/l)+2 powers. Ordinary carrying can only reduce each bit count.

In fact P<3U/2. For one component [a,b], P≤U−1−(2^(b+1)−2^a)+2^(b+1)=U−1+2^a<3U/2. With two components I=[a,b] is interior, so P≤U+2^(b+1)≤3U/2. Equality in the first inequality would require every bit of I to be one. For 0<q<l this contradicts k≤pq/l<q. The all-ones word has I empty, P=U and N=1. If l is the bit length of u, then u≥U/2, so N=P−u<U.

For arbitrary input width l (including leading zeroes), u≥U/2 is unnecessary for block concatenation. Both P and N are below 3U/2 since N=P−u. If N≥U, their expansions both contain U, and that bit can be cancelled from both masks. Only P can then have a terminal bit U. The zero word uses two empty masks.

## A rank ray at every first offset

Assume that all denominations through B=2^K are precisely the powers of two and that A=B+uQ is the first higher denomination, with Q dyadic, u positive odd and uQ<B. Assume unique shortest multisets and write f for their length. Take l=bitlength(u), U=2^l, so UQ≤B. Set H=floor(p(l−p)/l)+2≤floor(l/4)+2 with p=popcount(u). Form the above witnesses P,N.

The comparison A+NQ=B+PQ is at a point T with 2A−T=A−NQ>B+(u−U)Q≥B−UQ/2≥B/2. When PQ<B its two candidates have single centers A and B and ordinary masks of distinct lower powers. Their multisets differ, since the first contains A and the second does not. At least one candidate fails to be optimal. Its cardinality is at most H+1.

If PQ≥B, then UQ=B and the lower residual E=PQ−B is strictly below B/2. When 2B is a denomination, replace the old candidate by the center 2B with the ordinary mask for E. The distinct-candidates argument applies. Otherwise the two-copy multiset B+B is optimal at 2B because no length-one payment exists. Use this as the anchor with the ordinary mask for E. The original comparison has at most 1+popcount(P)≤1+H entries on the old side.

Start from the optimal anchor of the failing candidate and adjoin its mask in descending order until its first failed augmentation by p₀. The preceding optimum of size h omits p₀. Its total x is at least B and f(x+p₀)≤h. For a single-coin anchor, if t larger digits preceded p₀ then 2^(t+1)p₀≤B by their positions below B. With a double anchor all digits are strictly below B/2, giving 2^(t+2)p₀≤B. In both cases every requisite power through 2^h p₀ is available. The archived rank-step lemma yields a full progression of rank ≤h starting at x+p₀ with step p₀. We have h≤H and B≤x+p₀≤T<2A−B/2. The argument also handles empty masks, since an optimal anchor cannot itself be the failed candidate.

Thus every first deviation has an entire dyadic rank ray of height at most floor(l/4)+2 with at least B/2 room. Its actual width log₂(B/p₀) depends on the failed digit and may be less than l.

## A sharp lower family for the underlying comparison

Let u_m=(4^m−1)/3, m≥1. Among all signed sums u_m=P−N of powers of two, allowing repeated powers, the least possible maximum number of terms on either side is floor(m/2)+1.

Write w(x) for the minimum total signed weight. Cancelling opposite unit signs and carrying repeated unit signs establishes w(2x)=w(x) and w(2x+1)=1+min(w(x),w(x+1)). Appending one signed unit gives |w(x+1)−w(x)|≤1. These identities imply w(4x+1)=1+w(x). By induction, w(u_m)=w(u_m+1)=m. For the second identity use u_m+1=2(2u_(m−1)+1), the two weight recurrences, and the directly checked base m=1.

Further, every minimum-weight expansion of u_m consists exactly of its m ordinary positive bits. Any minimum representation has at most one signed unit and no repeated or opposite term at any position, since cancelling or carrying would shorten it. At odd u_m the residual after using +1 has weight w((u_m−1)/2)=m−1, whereas after using −1 it has weight w((u_m+1)/2)=m. The latter equality follows from u_m+1 even and w(u_m+1)=m. Removing the forced +1 and dividing the residual by four reduces to u_(m−1). Consequently max≥ceil(m/2) always; when m is even, equality would require a minimum-length expansion with both signs, which has just been excluded. For the matching upper bound, take c=ceil((m+1)/2) and replace the bottom c ordinary positive bits by the identity
u_c=2·4^(c−1)−1−Σ_(i=0)^(c−2) 2·4^i.
This spends m−c+1 positives and c negatives. Taking ambient s=2m gives limiting balanced height 1/4 and proves the optimality of the construction's leading coefficient as a one-comparison coding result.

## Counting obstruction at cone height

Every integer 0≤u<2^s has a minimum-weight nonadjacent signed expansion in positions 0,...,s. At an odd 4n+1 choose +1, and at 4n+3 choose −1. The recurrence and the Lipschitz bound imply these choices attain the minimum, and the following quotient is even (apart from termination at one). After s steps the nonnegative quotient is at most one by repeated rounding upwards, so the final bit uses at most position s.

Let F_L(z) count all length-L nonadjacent signed words by weight. With F_0=1 and F_1=1+2z, F_L=F_(L−1)+2zF_(L−2) by considering the final position. At z=1/2, F_L≤2(13/8)^L by induction because (13/8)^2≥13/8+1. Thus the number of 0≤u<2^s admitting any signed expansion of total weight ≤7s/32 is bounded by 2^(7s/32)F_(s+1)(1/2)≤4[(13/8)2^(7/32)]^s. The fraction goes to zero exponentially because 13^32·2^7<16^32. Allowing only odd u costs a factor two in the fraction.

A direct comparison between one A and one B with at most 7s/64 residual powers per side would have signed weight at most 7s/32. At almost every width-s offset this is impossible. This bounds the direct comparison route, without excluding shorter failed submasks or comparisons involving other denominations.

The same statement modulo 2^s costs at most a factor two. Cancel/carry while discarding multiples of 2^s until each lower position contains at most one sign. The resulting integer is strictly between −2^s and 2^s, so for nonzero residue v it is either v or v−2^s. Every fixed odd multiplier permutes residues and odd residues. A union bound covers any subexponential-sized collection of odd multipliers. An even multiplier with fixed valuation t has at most 2^t preimages per residue, which gives the corresponding factor. The menu must have subexponential total preimage multiplicity for the limiting assertion.

## Reproducible finite checks

Run `python check_join.py` in this directory. It independently checks every cyclic representation and room through 15 bits, the alternating identities up to m=200, the optimal NAF recurrence through 15 bits, and the exact integer decay inequality.

Run `python signed_blocks.py --max-budget 6` for independent exact residue coverage using signed digits and a top carry. For budgets h=1,...,6 the 4h−1 windows are completely covered. At widths 4h the counts of uncovered residues are 2, 6, 18, 46, 112, 260. These finite tests concern signed witnesses, not feasibility of any hypothetical coin set.
