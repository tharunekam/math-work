# Exact paired-primary isolation gives r < 2^69 at support 45

Assume the registered five-repeat hypotheses, total support 45, and 2^69 ≤ r < 2^70. The right bound is the previously established signed-cofactor result. All primes below T_71=2^71−1 are named. The complete sorted search gives 4,737 different possible first-21 vectors, with 725 different labels before supplementation. There are 52 possible complete shorter profiles: one with nineteen names and 51 with twenty. Supplement every twenty-profile with its first possible next name in its own test window, and for nineteen include both the first name and every eligible successor name. Of the 848 different names now used, 19 were outside the previous verified alphabet. The rechecked two Lucas extensions, three primary gcds, two variable cofactor orbits and three admissible new variable-order checks exclude those 19 as well. This allows all of the eleven assigned source positions and the independent T_163 spare to avoid the relevant small names.

The generic signed-cofactor upper product excludes all but three of the length-20 cases. Every remaining one would have to contain q=4r−1 below its 76-bit test cutoff. Without this root the exact abundance bound is below one. The length-19 case is excluded directly at the same cutoff: in the absence of another ordinary name at most one nonroot gives an additional correction, bounded by (8r−2)/(8r−3); with one new name each of the six possible actual first names yields an insufficient upper bound. Two new names contradict source separation.

## Exactly two A and B primary factors

For any saturated twenty-name row the 32 slots consist exactly of twenty additional names, eleven designated source positions and a further prime s. Write N=A=(13313^64+1)/2 or N=B=(39937^64+1)/2. Each has gcd one with the product of the four known repeat marks and with C, hence also with r. The primes dividing N are simple and squarefree by the unitary identity. Two are already designated. The only other conceivable prime divisor of N is s; its unique supplier would then keep it out of both variable successor cofactors. The charge argument of SIGNED-COFACTOR.md would force v₂(s+1)≥1024 on these rows, while every prime of N has order 128 for the respective base and is 1 modulo 128, giving v₂(s+1)=1. Therefore N=p p′ for the two distinct assigned primaries, both at least L=2^66−1.

Furthermore s cannot divide p+1 or p′+1. Such a donor also keeps s outside the variable cofactors; it would again have v₂(s+1)≥1024, although p+1 and p′+1 are at most N+1<2^980. Thus neither half-successor of a fixed primary can have s as a factor.

## A hypothetical fixed-source secondary

If q=dr−1 is the secondary assigned to donor p, write p+1=2qD and p′+1=2E. Every simple in D or E must be an unused named tip. The other assigned positions already have their own distinct suppliers; none can also divide either cofactor. The named tips in D and E are disjoint. The remaining odd factors, allowing arbitrary multiplicity, can only be the four known marks and r.

The five repeated primes are 1 modulo 1024. Also N≡1 modulo 2048 and both p,p′≡1 modulo 128. Write D₀,E₀ for the products of the corresponding disjoint subsets of tips. Since p′+1=2E one needs E₀≡1 modulo 64. Expanding (2qD−1)(2E−1) modulo 2048 and using (p−1)(p′−1)≡0 modulo 2048 yields

    (d−1)D₀ + E₀ ≡ 2 (mod 1024).

Enumerate all assignments of each tip to neither factor, D₀, or E₀, and keep the possible products ℓ=D₀E₀. For d=4 the three late cases have respectively 16, 28 and zero different products ℓ. The prime factors with no multiplicity restriction give a fixed-mark product m=13313^a 39937^b F^c P^j and an additional factor r^t. The exact elementary enclosure is

    N < (p+1)(p′+1) = 4 (dr−1) ℓ m r^t ≤ floor(N (L+1)^2 / L²).

It follows directly by bounding both factors 1+1/p and 1+1/p′ by (L+1)/L. All admissible fixed-mark products up to the displayed endpoint are enumerated. For each ℓ and t the lower and upper limits on r give exact integer bounds for the allowed m. Given one such m, set x=floor((N/(4dℓm))^(1/(t+1))). Integer Newton iteration terminates with explicit x^(t+1)≤floor(N/(4dℓm))<(x+1)^(t+1). The strict lower inequality forces r≥x+1. Starting with the first r≡13313 modulo 39936 at that point or above 2^69, test exact products until the upper bound is exceeded or r reaches 2^70. Every surviving r is tested for actual divisibility into C. There were 27,011 integer root isolations in total; precisely four progression instances reached the final enclosure, and none divided C.

## A hypothetical variable-source secondary

If q is selected as an F/P secondary, its donor is the entire prime dyadic layer; no secondary is chosen from that source in its composite branch. Write K=(b^(2^v)+3)/4. The earlier variable-secondary factorization gives K=qD. All factors of D are available simple tips and possibly s. If s occurs in D its donor has the known small affine secondary, so the other variable cofactors exclude s. The valuation bound now forces s≡−1 modulo 2^128. Otherwise D is exactly a subset product. In both cases for one such tip product D₀

    q ≡ ±K / D₀ (mod 2^128).

All D₀ are odd, and the search verifies their inverses. The true q is much smaller than the modulus. Enumerate K modulo 2^128 using K_next=4K²−6K+3, starting at K=(b+3)/4 and retaining v≥3 for F and v≥8 for P. Each orbit reaches its fixed point 1 at v=119, so all subsequent residues are included. No enumerated residue corresponds to q=4r−1 in the registered progression and the allowed range on any of the three rows. This also excludes variable donors.

Thus no remaining length-20 row can supply its necessary 4r−1, completing the bound r<590295810358705651712. The native research replay is `node semiprime-rows.cjs`; its source inputs and per-row details are in semiprime-r69.json. The separate Lean source SemiprimeEnclosure.lean formalizes the exact elementary two-factor bounds without assuming a factorization of A or B.
