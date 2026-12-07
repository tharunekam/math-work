# A hereditary product sieve for arbitrary residue palettes in ordinary B₃ rows

Let A be a nonempty finite B₃ subset of an integer interval of diameter R, let m=|A|, and let q₁,…,qₖ≥2 be pairwise coprime, Q=∏qⱼ. For each qⱼ suppose A is contained modulo qⱼ in a nonempty palette Sⱼ of sⱼ classes. Neither the palettes nor the row need come from a fixed polynomial, and the joint residue law may have arbitrary dependence. Then

    ∏ⱼ [1+(qⱼ/sⱼ−1)²/(qⱼ−1)]
       ≤ ∑_{χ mod Q} |m⁻¹ Σ_{a∈A} χ(a)|⁴
       ≤ 24R/m³ + 2Q/m².

A second upper bound is 8R/m³+4Q/m, which is useful at fixed Q. Every assertion is hereditary, since an arbitrary subset of A is again B₃. In particular for an n-site B₃ row of diameter ≤Dn³ the fraction ρ of sites lying in any such box obeys

    ρ³ ∏ⱼ [1+(qⱼ/sⱼ−1)²/(qⱼ−1)] ≤ 24D+2Q/n².

This permits the palettes, their moduli, their multiplicative translations and the row itself to change with n.

## The physical upper bound

Write r(d) for the number of ordered quadruples with a+b−c−e=d. At zero, B₂ gives r(0)=2m²−m. At nonzero d, fix a and first consider comparisons with {a,b} disjoint from {c,e}. From c+e−b=a−d, any two proper triples (c,e,b) with the same right hand side yield an equal pair of three-sums after swapping the negative sites. B₃ makes their multisets equal. Since b differs from c,e, its multiplicity is recorded with negative sign, so b is determined and {c,e} is determined with its repetitions. There are at most two ordered possibilities per fixed a. A comparison sharing a site arises in one of four cross-positions. After cancellation the remaining directed pair has difference d and is unique by B₂, while the canceled site has at most m choices. Thus r(d)≤6m. There are 2 floor(2R/Q) nonzero multiples of Q between −2R and 2R. Orthogonality of the characters gives the first upper bound from Q m⁻⁴ Σ_{Q|d} r(d). Alternatively count only the disjoint comparisons using 2m per d and bound all comparisons sharing a site by 4m³ regardless of their residue. This yields the stated second bound.

## Independent Fourier coordinates without an independent row law

Use normalized uniform counting measure on each cyclic finite group. For q=qⱼ put b=q/s−1 and g=(q/s)1_S−1. The function has mean zero, has squared L² norm b, and equals b everywhere on the palette. Skip coordinates with b=0. For any set of indices J, the function G=∏_{j∈J}gⱼ is supported in frequency on exactly those characters with nontrivial coordinates on every index in J and trivial coordinates outside J. Its expectation for the actual row law equals ∏_{j∈J} bⱼ, irrespective of dependence. Cauchy–Schwarz on the q−1 nontrivial Fourier coefficients gives

    (Σ_{χ≠1}|ĝ(χ)|^(4/3))³ ≤ (q−1)(Σ_{χ≠1}|ĝ(χ)|²)² = (q−1)b².

Expand the expectation of G in characters and apply Hölder with exponents 4 and 4/3. Tensor factorization of the Fourier coefficients of G shows that the sum of fourth powers of the row Fourier coefficients on this exact frequency support is at least ∏_{j∈J} bⱼ²/(qⱼ−1). These frequency supports are disjoint across J. Summing over all subsets J, including the constant term, yields the product. No step replaces the row by a product of its marginals.

There is a marginals-only version without a palette hypothesis. If πⱼ(r) is the row probability of r mod qⱼ, Parseval and Cauchy–Schwarz applied on the single-coordinate nontrivial frequencies give

    1+Σⱼ (qⱼΣ_r πⱼ(r)²−1)²/(qⱼ−1) ≤ 24R/m³+2Q/m².

If an infinite or varying finite B₃ row has n-site cubic-span prefixes, their subsequential profinite limiting laws satisfy the same additive bound by 8D for every finite collection of primes, using the second upper estimate and passing to the limit with Q fixed. Thus any set of primes on which the limiting marginal stays a fixed positive total variation distance from uniform has convergent sum of reciprocals. Indeed (Σ|π−1/q|)²≤q Σ(π−1/q)². The stronger product estimate applies when one common positive submass is supported on the simultaneous palettes.

## Cube contact and the all-budget incidence test

Fix integers C>0,k. Except for primes dividing C, the class set of Cx³+k mod p for primes p=1 mod 3 has size (p+2)/3. Its local factor is

    1+4(p−1)/(p+2)² = 1+4/p+O(p⁻²).

Their product diverges because the reciprocals of primes 1 mod 3 have divergent sum. Consequently the number of sites of ANY B₃ row in [0,O_C(n³)] that also belong to ANY fixed translate of C times the cubes is o_C(n). This is uniform in the translating integer k, since it leaves every palette size unchanged. The bound also applies to rows with no relation known between rank and the cubic parameter. By taking slowly growing finite collections of these primes with Q≤n², it gives o(n) encounters even with H(n) neighboring translates for some H(n)→∞. More explicitly, using the usual prime-number and Mertens estimates in the progression, one may take all such primes through y=(log n)/2, omitting the fixed prime divisors of C. Then Q≤n² for all sufficiently large n and the product is ≫_C(loglog n)². Any single translate captures O_C(n/(loglog n)^(2/3)) sites, and the union of at most H+1 such translates captures o_C(n) as long as H=o((loglog n)^(2/3)). For the prime progression input see Languasco and Zaccagnini, [On the constant in the Mertens product for arithmetic progressions](https://www.ams.org/mcom/2009-78-265/S0025-5718-08-02148-0/). This argument suffices to obtain the every-shell rank 1−o(1) in CanonicalNearTripleRank.md using ordinary B₃ only. The published cube sieve there gives stronger rates and works for real cubic coefficients and arbitrary perturbation intervals.

For an arbitrary finite cubic budget, this excludes cubically numerous subrows that occupy uniformly thin palettes on any divergent-reciprocal family of primes. It does not imply that the original integer row has such a subrow. The finite validator verify_hereditary_residue_sieve.py checks both inequalities exactly. Its replay passed 3,488 modulus collections and rows drawn from 436 ordinary B₃ rows and subrows. The Fourier tensorization and its asymptotic corollaries above are paper proofs.
