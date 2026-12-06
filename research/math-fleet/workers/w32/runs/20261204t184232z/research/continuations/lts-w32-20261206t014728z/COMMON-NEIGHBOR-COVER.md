# Pair-dependent two-block divisor cover: common-neighbor obstruction

Research-only, not the root. Let A and B be disjoint n-point Gaussian integer sets contained in disks of radii R_A and R_B (arbitrary centers). Let L be a finite alphabet of positive squarefree products of rational split primes p≡1 mod 4. Suppose every actual cross pair has N(a-b) divisible by at least one d in L. This is a hypothesis on the actual pairs, not a palette envelope.

## Exact local geometry

At p, use the invertible split coordinates (x+r y,x-r y), where r²=-1 modulo p. The norm-zero neighborhood of a is the union of the two coordinate lines through a. For two centers a,a', the intersection is two lines if their residues coincide, one line if exactly one split coordinate agrees, and two distinct points if neither agrees. Its size is respectively 2p-1, p, or 2. Indeed, if exactly one coordinate agrees, the two other-coordinate lines are parallel disjoint and each mixed intersection lies on the shared line. If neither agrees, only the two mixed intersections survive. A prime dividing N(a-a') is exactly a prime where at least one coordinate agrees.

For prescribed d,e∈L and a≠a', let g=gcd(d,e,N(a-a')), I=de/g. For p dividing just one divisor there are at most two local ideal cosets of index p. For a shared p dividing N(a-a'), the common neighborhood is a union of at most two cosets of index p (one or two lines). For shared p not dividing N(a-a'), there are two cosets of index p². Distinct rational primes have coprime Gaussian ideals. CRT therefore decomposes the simultaneous neighborhood into at most 2^ω(lcm(d,e)) translates of Gaussian ideals, each of index exactly I. The split prime ideal for a coordinate line has index p; the point ideal (p) has index p². Gaussian integers are Euclidean, hence every such ideal is principal, and points in a coset have separation at least sqrt(I).

A disk of radius R_B contains at most (1+2R_B/sqrt(I))² points of a single coset: disjoint disks of radius sqrt(I)/2 fit inside the enlarged disk, with touching boundaries of zero area. Consequently the number of common B-neighbors in the union divisor graph is at most

    C(a,a') = Σ_{d,e∈L} 2^ω(lcm(d,e)) (1+2R_B sqrt(g/(de)))².

The sum is an upper bound, not an equality: cosets and divisor choices can overlap. This applies whether the graph covers all or only some cross pairs. In the experiment we use the weaker algebraic upper bound 2^ω(lcm)(2+8R_B²g/(de)). No scalar-palette upper bound follows from this necessary condition.

## A close-pair consequence for complete coverage

For n≥4, the closest pair in A has separation δ≤2R_A/(sqrt(n)-1)≤4R_A/sqrt(n), by the same disjoint-disk area estimate. Its norm is positive and ≤16R_A²/n. Since g≤N(a-a'), d,e≥d_min, and every b∈B is a common neighbor under the complete coverage hypothesis, we obtain

    n ≤ |L|² 2^W (1+8 R_A R_B/(d_min sqrt(n)))²,

where W=max_{d,e∈L} ω(lcm(d,e)). In particular if d_min≥c R_A R_B/sqrt(n) for fixed c>0, and all divisors have polynomial height in n, then |L|≥n^(1/2-o(1)). The estimate 2^W=n^o(1) follows because the product of k distinct primes is ≥(k+1)!; polynomial height of lcm bounds k=O(log n/log log n).

This excludes a small-alphabet, very large-divisor complete-cover mechanism even if no full rational CRT period fits the physical window. It does not exclude growing alphabets of order sqrt(n), small divisors, or general masks with many uncovered pairs; nor is it a lower bound on arbitrary actual distances.

## Actual balanced search

In each of 12 scopes take the entire integer disk R=ceil(sqrt(8n)), partition candidates by parity, and start from the n nearest points of each color. For six alternating rounds select the n candidates maximizing first the number of actual edges hitting both separated prime blocks, then the total number of prime hits, then compactness (deterministic order). This is block coordinate ascent for coverage with a secondary additive score; it is not global optimization for palette. All mixed cross pairs are counted. All 12 norm palettes have gcd one; none improves the compact parity reference. Best coverage is 3147/16384 (19.21%) in the near-block n=128 scope. The large-block n≤64 scopes have no possible both-block edge because the least two-block product exceeds the disk squared diameter. In the n=128 large-block scope coverage is only 568/16384.

The separate review uses split-coordinate tests, BigInt direct differences, and scans the entire physical disk (both parities) for common neighbors of the saved closest pair, excluding A. Exact verification yields 12/12 scopes in which no n-point opposite color anywhere in that disk can cover every pair with these fixed A and divisor alphabet. This is exhaustive only for that fixed A, disk and alphabet. The analytic close-pair bound is loose in these small cases; do not conflate it with the exact physical enumeration. No new asymptotic saving or root proof.
