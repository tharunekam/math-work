# Joint dyadic deficit for the split level-18 cyclotomic forests

The Lean declaration `Erdos1052.SplitForestDyadic.level18Triple` states the four bounds for the original unitary-perfect integer. Its inputs are the unitary-perfect predicate, uniqueness of 53 as a repeated odd prime, and the valuation conditions below. The proof uses the registered R1 product identity, factors each Euler component, constructs the two descendant lists of actual primes, and applies the verified finite dyadic estimate. The [specialization compile](level18-projected-compile.json) passed on the source-bound R1 projection with warnings treated as errors. The clean replay against the complete canonical R1 import is running.

Assume a unitary-perfect n with 53 its unique repeated odd prime, a=v2(n) congruent to 2 mod 4, 3 dividing a, and e=v53(n) an odd multiple of 3k, where k=2^18. Write A=53^k. By the [stage-2 cofactor packet](../README.md), N=(A+1)/2 and C=A^2-A+1 are coprime squarefree divisors of n with at least two distinct prime factors each. The fixed-level Lean specialization only needs the cubic cofactor to be composite. A prime cubic cofactor would supply 1747 and then 19 and 5. Since the binary Euler component already supplies 5, this contradicts unique supply. Every prime factor of N or C is an ordinary prime supplied by the 53-component.

Let U and W be their full ordinary descendant forests, using the child relation from the [forest packet](../descendant-forest/README.md). Each ordinary prime has one supplier and each ordinary edge strictly decreases. Therefore the two forests are disjoint, even if their descendants were not known explicitly. Define B_U and B_W to be their summed binary valuations of p+1; V_U and V_W their summed 53-adic valuations; E_U and E_W their products of (p+1)/p. Cancellation inside each forest separately gives

    2^B_U 53^V_U = N E_U,
    2^B_W 53^V_W = C E_W.

Put d=k-V_U and f=2k-V_W. For either forest, E < 2^B since each factor (p+1)/p < 2 and B is at least the number of vertices. As N<A and C<A^2, the identities imply d>=1 and f>=1. The normalized dyadic ratios are

    t_U = 2^(B_U+1)/53^d = (1+1/A) E_U,
    t_W = 2^B_W/53^f = (1-1/A+1/A^2) E_W.

The first is strictly above 1. Importantly the cubic ratio is also strictly above 1, despite the negative linear term: C has at least two distinct prime factors, so its least prime factor p satisfies p <= sqrt(C) < A. Thus E_W >= 1+1/p > 1+1/A. Multiplying the latter by the positive cubic coefficient gives a strict lower bound 1+1/A^3 > 1. This is why the split yields two independent positive dyadic gaps rather than just the aggregate gap.

The [binary anchor argument](../binary-anchor-complement/README.md) gives 3,5,7,13 outside both forests, with product of their Euler factors 128/65. By the unitary product identity, E_U E_W < 65/64. Consequently

    1 < t_U, 1 < t_W,
    t_U t_W = (1+A^(-3)) E_U E_W
            < (65/64)(1+53^(-10)).

For a positive integer x the least possible dyadic ratio above one is R(x)=2^bit_length(53^x)/53^x; any feasible pair therefore satisfies R(d)R(f) below the cap. The exact rational loop checks every unordered positive pair of sum below 250 (15,500 cases); the separate integer loop uses repeated doubling for the individual minima and a strict integer floor for the joint upper endpoint. Both exclude every such pair. At sum 250, precisely (114,136) and (125,125) survive up to order in this relaxation. They are not claimed to be realizable.

It follows that V_U+V_W <= 3k-250. The 53-adic contribution from outside the full union of these forests is at least e-3k+250. The previous conditional aggregate estimate was 114. An upper bound for the outside contribution remains open.

There is also a binary-exponent consequence: t_U t_W>1 and d+f>=250 give 2^(B_U+B_W+1)>53^250>2^1431, so B_U+B_W>=1431. The four anchors have binary valuations 2,1,3,1, totaling 7. The 53-component has binary valuation 1 (e even), the binary component is odd, and the full product has binary valuation a+1. Thus the sum of ordinary binary valuations equals a. In particular a>=1438; since a=6 mod 12, necessarily a>=1446. This is a necessary bound from these forest constraints, not a comparison with all independent binary-exponent results in the ledger.

## Reproduction and remaining obligations

Run python3 -I verify.py; both exact algorithms run in that file. See stdout.txt and receipt.json. The [seven-module replay](full-kernel-65c8d6a.json) compiled immutable source commit `65c8d6a40cff30a6b5799119990b7f13506517f8` with Lean 4.33.1, replayed each module with `leanchecker`, and audited the declarations. Run `python3 replay-kernel.py --repo <math-work checkout> --lean-bin <pinned Lean bin directory>` to reproduce it. The [supplier-partition receipt](partition-kernel.json) covers `completeSupplierBound`. The [canonical factorization receipt](prime-factors-kernel.json) covers the ordinary supplier permutation. The [cofactor receipt](root-factors-kernel.json) covers the 1747 argument and the concrete descendant bounds. To replay all 16 source modules, including the specialization, pass `--formal <prepared formal-conjectures checkout> --revision <math-work commit> --output receipt.json`. The replay verifies the formal-conjectures and Mathlib revisions and the exact text of the registered R1 prerequisite. The larger-cutoff forest enumeration and all registered proofs retain their own owners.
