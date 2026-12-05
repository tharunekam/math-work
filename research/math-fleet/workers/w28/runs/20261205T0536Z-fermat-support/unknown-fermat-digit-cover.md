# A finite binary-digit cover excludes every larger Fermat prime

**Theorem.** Let F be a prime of the form 2^(2^h)+1 with F>65537. There do not exist positive integers m,T,b,c and an odd prime r distinct from F such that

    4φ(m) = 3m+1 = 2^T F^b r^c.

The conclusion holds uniformly in the Fermat index and all three exponents. Combined with the separate exclusions for 5,17,257,65537, and the fact that 3∤3m+1, it rules out every Fermat prime from the exact three-prime support of 4φ(m)=3m+1.

## A two-base approximation independent of the Fermat index

Write Fmin=2^128+1, R=2^32 and ρ=φ(m)/m. Since 2^32+1=641·6700417 and 2^64+1=274177·67280421310721, F≥Fmin. The equation gives ρ=3/4+1/(4m), excludes 2 and 3 from m, gives gcd(m,N)=1 for N=3m+1, and excludes r=3. Since m>2, 8|N and hence m≥M=ceil((8rFmin−1)/3). Also F|φ(m), so m≥F.

Each true prime p|m has p−1=2^a r^j F^e with a≥1 and j,e≥0. On all factors with e≥1 the summed reciprocals are less than or equal to

    r/[(r−1)(Fmin−1)],

by summing 1/(p−1) over all possible exponents. We can thus branch on the two bases 2,r alone, using this one allowance uniformly for every F. The possible extra choice p=F in that two-base list enlarges the search and preserves every actual solution.

For an integer height H use 1≤a≤H and powers 1,r,…,r^J with r^J<2^H≤r^(J+1). For e=0 the two exterior strips have total reciprocal mass at most

    [r/(r−1)]·[2^(−H)+r^(−J−1)].

In the box, 1+2^a can be prime only for a a power of two. For all other candidates, a proper divisor, or a failed Fermat congruence with a unit base, certifies compositeness. The script discards 3 and r, which cannot divide m. It keeps every genuine remaining prime. Composite survivors give extra branches only. It treats all retained values above the branching cap by adding their reciprocals to the exterior budget, rounding upward at each step. For an included product U=A/D and remaining mass upper bound Q, the actual ratio lies in [U(1−Q),U]. Comparing this to (3/4,3/4+1/(4M)] allows a node to be removed only when the two intervals are disjoint. The search is exhaustive over every actual subset of the retained candidates. It uses exact integer and rational arithmetic.

The first pass uses H=44, branching cap 2^39 and mass scale 10^19. The second uses H=200, cap 2^170 and scale 10^80. All prime bases 5≤r≤2^20 are enumerated by Eratosthenes. Of 82,023 bases, 73 needed the second pass and none survived. These two passes visited 935,863 and 1,133 nodes respectively.

## Preparing the binary-digit obstruction

First r≤2^36. Indeed if r>2^36 and F≥Fmin, all factors involving either odd base have total reciprocal mass at most 2/2^36+2^(−72)<2^(−34). This follows by summing the geometry separately for the two odd exponents, using r−1≥2^36 and F−1≥2^36. The remaining candidate primes are Fermat numbers of indices ≥1, since p=3 is excluded. The reciprocal Euler product over all such Fermat numbers including composites is 3/4, by telescoping ∏(1+2^(−2^j)) for j≥1. Omitting the composite 2^32+1 improves this bound by a factor 1+2^(−32). Multiplying by 1−2^(−34) still gives more than 3/4+1/(4·2^36), whereas m≥F>2^36. This excludes the proposed r.

Suppose henceforth 2^20≤r≤2^36. Pure prime factors p=1+2^a other than 5,17,257,65537 must have Fermat index at least 7. Their total reciprocal mass is less than 2^(−127), by summing 2^(−2^i) for i≥7. The total F-bearing loss is also less than 2^(−127), and all remaining r-bearing terms have mass at most 1/(r−1). Thus the combined loss outside the four specified factors is less than 2^(−19). The Euler product of all four is

    ρ₀ = (3/4)/(1−1/R).

If even one were absent, the pure four-factor contribution would be at least ρ₀(1+2^(−16)), since the largest of the four primes is 65537. Even after multiplying by 1−2^(−19), this exceeds 3/4+1/(4Fmin). This contradicts the equation, so all four divide m.

Write w=1−ρ/ρ₀ for the multiplicative loss of the other actual factors. The exact normalization gives

    w = 1/R − (1−1/R)/(3m),
    0 < r/R−r w < r/(8Fr−1) < 1/F.

For the selected prime factors of the form p=1+2^a r put B=Σ 2^(−a), each distinct factor counted once. By reduction modulo 3, the permitted a are even when r≡1 (mod 3) and odd when r≡2 (mod 3). For U₁=Σ 1/p over precisely these factors,

    0 ≤ B−rU₁ ≤ (1/r)Σ_{a≥1}4^(−a) = 1/(3r).

Let U be the total reciprocal mass of all the factors after the four mandatory ones. The other e=0, j≥2 factors cost at most 1/[r(r−1)]. The unknown pure Fermat factors and all e≥1 factors cost less than 2^(−126) together. Consequently

    U−U₁ ≤ 1/[r(r−1)] + 2^(−126),
    U ≤ 1/(r−1) + 2^(−126) < 2/r.

For finitely many factors 0≤u_i≤1, the first two Bonferroni bounds give 0≤Σu_i−(1−∏(1−u_i))≤Σ_{i<j}u_i u_j≤(Σu_i)^2/2. Applying this to U and w gives

    |B−r/R| ≤ 1/(3r) + 1/(r−1) + r·2^(−126) + 2/r + 1/F < 4/r.

For the last inequality use r/(r−1)≤9/8, r²·2^(−126)≤2^(−54), and r/F≤2^(−92). Since B≤2/3 for either allowed parity of a, r/R≤2/3+4/r<1. It remains to cover exactly the blocks 2^j≤r<2^(j+1) for 20≤j≤31.

## The finite cover and its exact size

Truncate B to indices a≤j. The tail is at most 2^(−j), so there is an integer I, a subset sum of positions 2^(j−a) over these a of the permitted parity, with

    |r − 2^(32−j) I| ≤ 5·2^(32−j).

For each block and parity the code generates all these subset sums up to the largest center that can meet the block, constructs the closed integer intervals in the display, intersects them with the block, and merges overlaps. Discarding a partial sum above the upper cutoff is safe because later summands are nonnegative. It then retains the appropriate congruence r≡1 or 5 modulo 6. Small divisors and a failed base-two Fermat congruence eliminate certified composites, and any composite passing those tests is harmless. Every genuine base remaining in the cover goes through the same two-base interval search.

The two parities together supplied 40,960 integers in each block j=20,…,30, and 40,958 for j=31. The total was 491,518 integers, of which 84,193 passed the compositeness filters. Of these, 1,315 needed the fine interval pass and none survived. The individual fine-pass counts in order j=20,…,31 were 33,47,113,144,135,135,122,123,121,106,121,115. This excludes the remaining prime bases.

The standalone standard-library programs are unknown-fermat-rank-two-certificate.py (low primes and reusable interval check) and unknown-fermat-digit-cover.py (high bases). Run each with Python 3 and no arguments. They check their complete-pass results by assertion. The high-base program loads the first from the same directory.

## Transfer to all two-prime supports

**Corollary.** There is no solution with 4φ(m)=3m+1=2^T q^b for an odd prime q and b>0.

Use the independently proved rank-two Fermat-divisor theorem in rank-two-fermat-divisor.md (Git blob 4aafc750fefe235281106bf8d8dcd0eb6869bc5c, with its finite certificate b9ddd735b664f0af056e209979cbd770ddbc0c40). Its precise premise is the two-prime equation above and its conclusion gives m≥2^16384+1. It obtains this by checking the possible products D of 5,17,257,65537 against the odd prime divisors of 3D+1, and then exhibiting proper divisors of F₅ through F₁₃. It assumes no upper bound on q or on b.

As before q≠3, and every prime divisor of m has predecessor of the form 2^a q^j. If q>2^36, there are no additional odd bases, so the mixed mass is at most 1/(q−1)≤2^(−36). The same pure Fermat product with the composite F₅ omitted gives ρ(m)≥(3/4)(1+2^(−32))(1−2^(−36)), greater than 3/4+1/(4·2^36). Since q|φ(m), we have m≥q, a contradiction. Thus q≤2^36.

For the resulting q, 8qFmin<2^168. In particular 3m>8qFmin, m≥ceil((8qFmin−1)/3), and m≥Fmin. These are exactly the size properties used from the third prime: the interval upper endpoint, the comparison that forces the four known Fermat factors when q≥2^20, and the bound q/(3m)<1/Fmin used in the digit estimate. In the two-base problem there is no F-bearing reciprocal mass. The positive allowance q/[(q−1)(Fmin−1)] in the code remains a valid overestimate. Replacing r by q in the earlier classification, interval pruning, parity rule and digit cover therefore includes every hypothetical solution of this rank-two equation. The two exhaustions already proved that none survive.
