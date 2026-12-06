# Quantitative bounds for Erickson's conjecture

Let m be the number of colors to avoid on an infinite induced clique and c>m the number of colors used on the whole countably infinite complete graph. For every integer m≥3, the following ranges have exact-coloring constructions.

| Range | Proof and verification |
| --- | --- |
| Every c>m when 3≤m≤1,564 | [Fixed targets, finite witnesses and credited families](../affine-grid/direction-cycle/balanced-range-1564.md) |
| Every c>m when m≥11,999,743 | [Finite-field intervals and gap verification](affine-strip/PARTIAL-INTERVALS.md) |
| Every m<c≤25m | [Four constant roles, ordered attachments and finite graph certificates](affine-strip/TWENTY-FIVE.md) |
| For ratios 25, 40, 60, 100, 200 and 400, every m<c≤Km from the corresponding target threshold | [Six thresholds and the divisor certificates](affine-strip/RATIO-ENVELOPE.md) |
| Every c≥512m | [Balanced six-slot and seven-slot construction](../affine-grid/direction-cycle/balanced-slots-512.md) |
| Every c>m with c and m incongruent modulo three | [Cyclic construction and small finite cases](../modulo-three/README.md) |

The [coverage index](../affine-grid/symbolic-coverage.json) also records individual targets outside the consecutive range and infinite families near triangular numbers. These results bound the possible remaining cases by 1,565≤m≤11,999,742 and 25m<c<512m, with c congruent to m modulo three. The six ratio thresholds raise the lower bound on c further as m increases. For example, when m≥4,499,059 the only pairs remaining in this region have c>400m. Native Lean verification of the combined range theorem is pending.

## The original explicit large-target sieve

Let P(c,m) mean that every exact c-coloring of the edges of the countably infinite complete graph contains an infinite complete subgraph using exactly m colors. Put M=2,162,148,229,120. For every pair of integers with M≤m<c≤1500m, the construction below proves ¬P(c,m). Combined with the [separate c≥1500m theorem](../affine-grid/direction-cycle/quantitative-1500.md), it covers every c>m≥M. This gives an explicit finite search region; it does not determine every remaining pair.

## A finite bipartite coloring

Suppose a is a prime greater than 1500, g=c−m>0, and a does not divide g. Let W be a positive integer such that every interval of W consecutive integers b contains one for which L=ab−g is coprime to a!. Assume m≥20a²W.

Choose b in the last W integers at or below floor((c−2)/a). The lower endpoint is positive by the assumed bound on m. Put r=c−1−ab. Then 1≤r≤aW, and L=m−1−r. Since r+1≤2aW≤m/(10a), L is positive and b<1500m/a≤(a−1)m/a<L. Also L=ab−g<ab. Thus ℓ=ceil(L/a) satisfies 1≤ℓ≤b. The inequalities m/a≥20aW≥20r and (r+1)/a≤r give ℓ≥19r. Finally b/ℓ≤1500m/(m−1−r)<1501 because a>1500.

Take disjoint finite anchor classes A and B of sizes a and b. Give each A–B edge a private color. Use a single baseline color within A and on every edge involving the infinite tail. Color edges within B independently and uniformly from r fresh colors. When r=1 every subset of at least two B vertices sees its sole color. In general the probability that some ℓ-subset of B misses some color is at most

    C(b,ℓ) r (1−1/r)^T(ℓ) ≤ r (1501/e⁸)^ℓ < 1,

where T(n)=n(n−1)/2. Indeed C(b,ℓ)≤(eb/ℓ)^ℓ, and (ℓ−1)/(2r)≥9. Also r≤(3/2)^ℓ, and e>8/3 gives e⁸>(3/2)·1501. Fix an outcome in which all ℓ-subsets see every fresh color. The full infinite graph has exactly ab+r+1=c colors because ℓ≤b.

Every infinite induced complete subgraph contains infinitely many tail vertices. With x selected A-anchors, y selected B-anchors and z internal B colors, its palette size is 1+xy+z. If this were m, then xy=L+r−z≥L, hence y≥ℓ since x≤a. Therefore z=r and xy=L. The option x=1 contradicts y≤b<L. Every integer x between 2 and a has a prime divisor at most a, contradicting the coprimality of L with a!. This constructs the desired counterexample coloring.

## Arbitrarily large m

First suppose m≥2⁹⁶. Let a be the smallest prime strictly greater than 3000 which does not divide g. Such a prime exists, and all t preceding primes above 3000 divide g. Set U=2^t. The product of those t distinct primes divides g, so U¹¹≤g<1500m<2¹¹m. Bertrand's postulate in the consecutive dyadic intervals starting at 3000 gives a≤6000U<2¹³U.

Let F consist of the seven primes up to 17 and the t preceding primes above 3000. For each p<a, divisibility p|ab−g excludes one residue class of b modulo p. The density δ of indices avoiding the forbidden classes for F is the product of (1−1/p) over F. The first seven factors have product 92,160/510,510>1/6; every remaining factor is at least 1/2. Hence δ>1/(6U).

In an interval of W consecutive b, inclusion–exclusion and the Chinese remainder theorem bound the count avoiding F below by Wδ−2^(t+7). In that same interval the count avoiding F and hitting one specified forbidden class for a prime p outside F is at most Wδ/p+2^(t+7). Each individual congruence count differs from its expected interval length divided by its modulus by less than one. There are 423 remaining primes 17<p≤3000, whose reciprocal sum is less than 19/20. The executable verifies this by summing integer upper bounds, obtaining at most 941,203,414/1,000,000,000. Their union therefore leaves at least

    W/(120U) − 424·128U

admissible b. At W=2²³U² this quantity is positive. The prime a itself is automatically avoided because a does not divide g. Furthermore 128a²W<2⁵⁶U⁴<2⁶⁰m^(4/11)≤m for m≥2⁹⁶, since 96·7≥60·11. In particular m≥20a²W, as required by the coloring argument.

## Two finite prime bounds

Suppose first that 2⁴²≤m<2⁹⁶. The product of the eleven consecutive primes from 1511 through 1583 is 125,453,476,135,239,236,488,802,473,835,550,523, exceeding 1500·2⁹⁶. Thus one of these primes does not divide g. Choose it as a.

Write Q=510,510, the product of the first seven primes. Since a is a unit modulo Q, the values b with gcd(ab−g,Q)=1 are a translate of the reduced residues modulo Q. For W=49,152, checking every cyclic start gives at least 8,866 such values in every interval of length W. For a prime 17<p<a the additional forbidden indices have the form b=b₀+pj. There are at most ceil(W/p) consecutive choices of j. Since ap is a unit modulo Q, the choices with gcd(a(b₀+pj)−g,Q)=1 again form a translate of the wheel's reduced residues, this time in j. The program takes the largest number of reduced residues in any interval of length ceil(W/p), and sums those maxima over every prime 17<p<1600. The resulting 8,858 is smaller than 8,866. Removing the excluded values therefore leaves at least eight valid choices of b. Here 26·1583²·49,152=3,202,405,859,328≤2⁴², so the coloring inequality holds.

Finally take M≤m<2⁴². The product of 1511, 1523, 1531, 1543 and 1549 equals 8,420,868,824,132,701>1500·2⁴². Choose one of these primes not dividing g. With W=45,056 the wheel minimum is 8,126, while the sum of maximum exclusions over 17<p<1549 is 8,117. This leaves at least nine valid b. Now 20a²W≤20·1549²·45,056=M exactly. The three m ranges cover the stated theorem.

## Verification and prior work

Run `node large-target-sieve.mjs` and compare its output to verified.json. The executable enumerates and verifies the primes, prime products, rational reciprocal bound, complete cyclic wheel minima and maxima, and numerical cutoffs. It checks finite arithmetic. An independent enumeration reproduced each wheel interval minimum and maximum, the sums 8,858 and 8,117, both prime products, and both numerical cutoffs. The analytic proof above supplies the infinite quantifiers and the probabilistic existence argument. This research has no native Lean verdict.

Stacey and Weidl established the sufficiently-large-total theorem for each m. Ranđelović proved the full all-c statement for every sufficiently large m. His Section 2 uses private bipartite edges and random colors inside one part. That construction and the earlier W253 arithmetic sieve motivate this calculation. The contribution recorded here is the explicit divisor-avoidance and occupancy estimate, the two exact finite wheel certificates, and the resulting numerical range. The wheel condition is a primorial Jacobsthal bound. Costello and Watts give a more general computational bound; the specific wheel inequalities used here are checked directly. [Stacey and Weidl (1999)](https://www.sciencedirect.com/science/article/pii/S009589569891855X) · [Ranđelović, Sections 2–3](https://arxiv.org/html/2512.04233v1) · [Costello and Watts](https://doi.org/10.1090/S0025-5718-2014-02896-2)
