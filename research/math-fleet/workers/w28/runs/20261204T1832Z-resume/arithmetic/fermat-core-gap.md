# A quantitative Fermat-factor exclusion at the nonattained centre 3/4

Paper result within the existing w28 Erdős 50 investigation. It applies to true squarefree totient ratios, without bounds on the raw defect, the common divisor, the rank, or the landing offset. An odd prime p is called a Fermat prime here if p−1 is a power of two. These are precisely the primes among F_j=2^(2^j)+1: if p=2^t+1 and t has an odd divisor greater than one then this integer factors. For ratios in (2/3,1] the primes 2 and 3 are absent, so only F_j with j≥1 need be considered.

**Theorem.** For every fixed integer J≥0, all squarefree patterns m with at most J non-Fermat prime factors and gcd(m,6)=1 have a positive uniform gap from 3/4. In particular their eligible positive vertices (P⁺(m)<4φ(m)/(4φ(m)−3m)) are finite. This rules out the corresponding ultra-close and fixed-defect entries, including defect one, even when the exceptional primes may range freely and no upper bound is imposed on the number of Fermat factors. It implies that along any sequence of squarefree ratios tending to 3/4 the number of non-Fermat factors tends to infinity.

The following explicit, very weak gap is sufficient. Put T₀=1 and T_(i+1)=2 max(1,J) T_i exp(1000T_i). The gap can be taken as (1/2)exp(−1000T_J). When 2 or 3 divides m the separate gap 1/12 suffices.

## Binary expansion of the reciprocal product

For a subset S of {1,2,…} let C_S=∏_{j∈S}(1+2^(−2^j)). Infinite products converge. Expanding gives

    C_S = 1 + ∑_{t≥1, every set bit of t has index in S} 2^(−t).

Each exponent is produced once by uniqueness of binary expansion of the nonnegative integer t (bit 0 is the units bit). The displayed fractional bits are the ordinary digits, since all odd t have digit zero and an infinite tail of ones never occurs. The product for the full index set is 4/3: its digits equal one at every positive even t. Omitting an index j forces a block of 2^j zeros at positions t=2^j,…,2^(j+1)−1. In particular infinite S with infinite complement gives an irrational product because the digits have arbitrarily long zero runs and infinitely many ones. Finite and cofinite S give rational products by the product identity.

In bounding true ratios we can enlarge the allowable S to *all* subsets that omit 5. This is valid because F₅=4294967297=641·6700417 is composite. It avoids any assumption on how many other Fermat numbers are composite or prime.

## A uniform gap when the non-Fermat core is specified

Let H be a squarefree product of odd non-Fermat primes other than 3; H=1 is allowed. For every S with 5∉S we prove

    |(φ(H)/H)/C_S −3/4| ≥ exp(−1000H).                                (1)

Let y=4φ(H)/(3H). When y<1, y has denominator at most 3H and C_S≥1, giving |y−C_S|≥1/(3H). Equality y=1 is impossible since H is odd. If y>1, we have 1<y≤4/3, and its reduced denominator D is odd and at most 3H. Its nonzero binary fractional part is therefore purely periodic with period at most D (multiplication by 2 permutes nonzero residues modulo D), and every block of D consecutive fractional digits has at least one one.

Let j₀=max(6,ceil(log₂D)), M=2^j₀, N=4M−1, and put S*=(S∩{1,…,j₀−1}) ∪ {j:j≥j₀}. If the first N fractional digits of C_S agree with those of y, neither j₀ nor j₀+1 may be omitted, since the resulting zero block of length at least D lies wholly in those N positions. Indices j≥j₀+2 cannot influence those positions. Thus C_(S*) and y would have the same first N fractional digits.

But C_(S*)=(4/3)∏_{1≤j<j₀, j∉S}(F_j−1)/F_j. Equality with y would require the rational φ(H)/H to equal the displayed finite product without the 4/3. Its reduced numerator is a power of two. When H>1, the least prime p of H is non-Fermat, so p−1 has an odd prime divisor ℓ<p. This ℓ divides φ(H) and does not divide H, so an odd factor survives in the reduced numerator of φ(H)/H. For H=1 the finite product is strictly below one since the omitted F₅ occurs in it. Both cases rule out equality.

The denominator of C_(S*) is at most 3∏_{j=1}^{j₀−1}F_j=F_(j₀)−2<2^M, by the elementary Fermat product identity. Distinct rationals y and C_(S*) consequently have distance greater than 1/(D2^M)>2^(−N), since D≤M. This contradicts the length-N agreement. As y has odd denominator D>1, it is at distance at least 1/(D2^N) from every boundary of the N-digit dyadic partition. The failure of length-N agreement therefore gives |y−C_S|≥1/(D2^N). Finally 1≤C_S≤4/3 and |(φ(H)/H)/C_S−3/4|=3|y−C_S|/(4C_S). The bounds D≤3H and N≤256D give (1) with the stated absolute slack.

## Uniformity in the exceptional primes

Write the non-Fermat factors of m as h₁<…<h_s, with s≤J, and H_i=∏_{j≤i}h_j. Keep the same set of Fermat factors F at every step. Deleting all remaining non-Fermat factors after H_i changes the ratio by at most J/h_(i+1), using 1−∏(1−1/p)≤∑1/p. If the final distance were smaller than (1/2)exp(−1000T_J), (1) and H_i≤T_i would force h_(i+1)≤2J exp(1000T_i) whenever i<s. Induction gives H_s≤T_s, and applying (1) at the end contradicts the supposed distance. When J=0 simply use (1). A positive uniform gap bounds A=r_m/(r_m−3/4) on the positive side; eligibility therefore bounds the largest prime of a squarefree product, leaving finitely many possibilities.

## Exact pure-Fermat roots

With no exceptional primes, the only eligible vertices are the five products m_j=∏_{i=1}^j F_i, 0≤j≤4. Indeed if an index i is missing then even the full formal product with only F_i omitted gives r_m≥(3/4)F_i/(F_i−1), hence A_m≤F_i. Selecting any later F_j would violate eligibility. The omitted F₅ prevents a prefix beyond j=4. For the consecutive prefix, 3m_j+1=2^(2^(j+1))=4φ(m_j), hence k_m=1 and A_m=F_(j+1)−1>P⁺(m_j). The primality of 5,17,257,65537 is verified by trial division through the integer square root; the first divisor for F₅ is 641. No assertion about later Fermat primes is involved.

**Remaining arithmetic obstruction.** A bounded number of non-Fermat factors is now excluded at arbitrary offset and rank. The possible defect-one family with an unbounded number of such factors is not counted here. No conclusion follows about the total close-landing weight or the existence of a positive derivative.
