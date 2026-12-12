# Correlated rational translate tiles: exact complete palettes and private-denominator secants

Research only, delegated while generation 151 holds the root (expires 2026-12-12 19:33:20 UTC at registry recheck). Starting w32 head 8208260931af985839bfc18ad4d2f28f9b49c03a. New public run lts-w32-20261212t185126z-rational-translate-tiles. Exact root remains open in the committed packet.

## 1. Arbitrary rational targets: actual collision secants

Scale a common integer-denominator pin lattice so the pins a are integral. A target b=t/q has t=(t_x,t_y) integral, q>0 odd, gcd(t_x,t_y,q)=1. Write N for squared Euclidean norm and dot for scalar product. Suppose a and a' are distinct integer pins at which the label of b is also attained by some targets with reduced common coordinate denominators r and s, respectively. The competitor targets need not be equal and their denominators need not be coprime to q.

For p^e exactly dividing q write f=max(v_p(r),v_p(s)). If e>2f, the two actual equality certificates imply p^(2e-2f) divides N(t-qa) and N(t-qa'): the competitor label has reduced denominator dividing r² or s². Subtract the two numerators. Since 2e-2f>e, and p is odd, p^(e-2f) divides dot(t,a-a'). Also p^e divides N(t), by reduction of either numerator modulo p^e. Both t coordinates are units at p: otherwise primitiveness and the zero norm congruence would be contradictory. The identity

    t_x² N(v) = (t_x v_x+t_y v_y)(t_x v_x-t_y v_y) + N(t) v_y²

therefore yields p^(e-2f) | N(a-a'). Multiplying over primes gives the exact positive divisor

    D = q/gcd(q,lcm(r,s)²) | N(a-a').

For squarefree q this simplifies to q/gcd(q,lcm(r,s)). If all competing distinct target denominator classes overlap q in gcd at most H, then every two eligible pins satisfy N(a-a') >= q/H^4 (or q/H² when q is squarefree). This uses gcd(q,r²)<=gcd(q,r)² and gcd(q,lcm(r,s)²)<=gcd(q,r²)gcd(q,s²). The bound does not require reciprocal form, squarefree competitor denominators, equal target norms, or clean Gaussian numerators.

Consequently in a pin disk of radius R there are at most (1+2RH²/sqrt(q))² eligible pins for this target, by packing disjoint disks of radius sqrt(q)/(2H²) into a disk of radius R+sqrt(q)/(2H²). For squarefree q replace H² by H. Eligibility means actual repeated labels at a different denominator class. If there is exactly one target in each of n distinct classes, every other target contributes a singleton at the pin; averaging shows K>=n-(sum_b eligible_cap(b))/|A|. This is a restricted actual-palette lower bound, not the unrestricted conjecture.

In particular, for pairwise coprime odd denominators q, two eligible pins must have q | N(a-a'). If q exceeds the pin diameter squared, each target can have at most one such pin. This does not imply any bound on same-class collisions for large quotas.

## 2. Exact translated rational-unit construction

Let A be a finite integer grid mask. Partition a subset of its centers into nonempty disjoint C_j. For each class choose a rational unit w_j=t_j/q_j with q_j odd, gcd(t_jx,t_jy,q_j)=1, and N(t_j)=q_j². The q_j are pairwise coprime and >1. Set B=union_j(C_j+w_j). Every B point has reduced common coordinate denominator q_j, so colors are disjoint and no distinct classes intersect. A single class is injective under translation. In the balanced examples C_j partition A.

Write U_j=A-C_j, an actual integer vector difference set. For each u in U_j the squared label is

    F_j(u) = N(u)+1-2 dot(t_j,u)/q_j.

If F_j(u)=F_j(v), subtraction gives q_j | dot(t_j,u-v). The identity from section 1 and unit property of t_jx modulo q_j give q_j | N(u-v). Thus when q_j>diam(U_j)^2, F_j is injective on U_j. Also F_j(u) is integral iff q_j divides dot(t_j,u). If q_j>max N(U_j), this is equivalent to u=0. Every class includes u=0 since C_j is a nonempty subset of A. Across distinct coprime denominator classes, actual labels can agree only if integral, hence only at the label 1. The exact complete attained palette is

    K = 1 + sum_j (|A-C_j|-1).

In particular K>=1+g(|A|-1), where g is the class count: for any chosen c in C_j, the |A| translates a-c are distinct. All pins are injective if the C_j partition A, since within-class differences are distinct and only the center class has its label 1 at a given pin. This excludes asymptotic compression for this entire rational translate family, including growing correlated quotas. It is not a statement about arbitrary rational two-coordinate masks.

For A={1,...,M}² and k|M, put g=k² and s=M/k. Tile C_j are contiguous s-by-s squares. Each U_j has (M+s-1)² actual distinct displacement vectors. Interleaved control C_j instead consists of one residue class pair modulo k, still s² centers per class, and its difference set has (2M-k)² vectors (the intervals of length M overlap, since M>=k). Therefore

    K_tile = k²((M+M/k-1)²-1)+1,
    K_interleave = k²((2M-k)²-1)+1.

The second control uses -B, preserving every B endpoint norm and denominator; U_j becomes A+C_j and the sign of the shift reverses. If q_j>8M², the integral label is absent and K_reflected=k²(M+M/k-1)². All three formulae count every mixed pair, not just necessary residue possibilities. Tile versus interleave matches the center grid, prime classes, quotas and radius envelope but not the individual endpoint radii. Reflection matches them exactly and has the smaller gain g-1. No claim of improvement over the ordinary square grid.

## 3. Effective primitive subperiod, two separated prime blocks

Let q_j be products of distinct split primes, choose a Gaussian integer alpha_j of norm q_j with exactly one Gaussian orientation at each prime and set t_j=alpha_j². The unit w_j=alpha_j/bar(alpha_j) has reduced denominator q_j. Both coordinates of t_j are units mod every prime of q_j by isotropy and primitiveness. Choose all q_j pairwise coprime and greater than 8M². With Q=product_j q_j and G=product_j alpha_j, multiply all coordinates by Q and divide by G. The resulting integer points are

    A' = bar(G) A,
    B'_j = bar(G) C_j + (bar(G)/bar(alpha_j)) alpha_j.

This is a similarity with squared scale Q, so it does not change palette cardinality. Each integral squared label equals Q F_j(u). The matched-center label is Q. For each p|q_j a horizontal unit step from some center c inside the square gives numerator q_j(N(u)+1)-2 dot(t_j,u) nonzero mod p. Since Q is squarefree, that edge has normalized label nonzero mod p. Thus the complete gcd is exactly one for tile and interleaved configurations, not merely a raw subperiod with a common factor. Every p is genuinely active in the sense that labels divisible by p and labels not divisible by p both occur. The reflected control gcd is checked in each experiment, not asserted generally.

All normalized physical radii are <=sqrt(Q)(sqrt(2)M+1), giving R/Q <= (sqrt(2)M+1)/sqrt(Q). This tends to zero as Q grows far faster than M². Arbitrarily widely separated blocks of split primes can be used in each q_j (e.g. allocate arbitrarily large products in one block and add a fresh split prime far beyond it in a second block). The classical divergence of sum_{p=1 mod 4} log(p)/p allows arbitrary growing total weighted mass if the prime blocks expand; this fact is not a proof of palette compression and the finite tests below do not establish growth. The construction has actual cross-class overlap at label 1, actual intra-class translation reuse, and genuinely active prime support after normalization, but K>=n for all choices.

## 4. Exact computation and review

The executed JS rational formula enumerates every mixed edge in 11 cases times 3 modes, totaling 613728 mixed edges and 613728 denominator/Cartesian numerator checks. The separately implemented Python replay constructs primitive Gaussian integral coordinates directly and reproduces 613728 complete mixed edges. It checks disjointness, distinctness, the complete scalar norm gcd, all physical radii, all per-pin counts, all group palette counts and the integer-edge counts. Every tested configuration is primitive and genuinely subperiod after normalization; all pins injective. The two code paths are independent arithmetic implementations by the same worker, not an external reviewer. In 10 of 11 cases tiles improve the interleaved control; the single class case ties. The largest n=256,g=64 case has K=18433 vs 36801 (interleave), 18496 (reflection); K remains linear or larger and far above the target. The n=256,g=16 case gives 5761 vs 12529. The controls, parameters and prime seeds were selected by the worker. Neither finite experiment proves a growing weighted mass claim.

Python source SHA256 47cd8e2b9c8fb6593475c86ab9671f73c9df04b31bc37d379ccd085713625e7a; emitted Python JSON SHA256 a31fe725e97c4b49b3409dbeeece6167dd97af02c4e2540df7fe950edef118cc. JS result is committed separately, with all shared fields reproduced by the replay. The original 361/373 and 854 research checker jobs were read back as successful, not root acceptance. No local Lean found; elementary interfaces are staged uncompiled while the foreground holder owns the aggregate. No submission or site ownership change.
