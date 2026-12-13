# Removing the canonical pin: nearest-word decoding

Research-only, generation 159. The balanced root is still open.

## Construction

Take disjoint blocks of distinct split odd rational primes of widths k_b >= 4. For each p choose a Gaussian factor pi_p of norm p, and let P be their product. For an orientation word s let g_s be the product of pi_p or its conjugate according to whether s flips p. Take S to contain exactly one flip per block, and choose a shift word tau with at most one flip per block and zero in at least one block. Let U be a finite set of nonzero Gaussian integers of radius at most r, including 1,2,3, and assume every p>4r^2. With Gaussian units u and rho in {1,i}, define

 A = {2 g_s v : s in S, v in U},
 B = rho A + u g_tau.

The even-coordinate points A and odd-norm points B are disjoint. Unique factorization and N(v)<p give disjoint orientation words within A, and multiplication by a nonzero number is injective within a word. Thus n=|U| prod k_b on both sides. Their physical radius is bounded by (2r+1)sqrt(P); take P>(2r+1)^2 for strict subperiod radius. Each actual mixed displacement has a common pi_p factor for some p in each block: the three words s,t,tau have at most three flipped positions, leaving at least one common canonical orientation. For a fixed prime in a block at which tau does not flip, the proportion of edges covered in this way is at least (1-1/k_b)^2. Blocks can be chosen beyond arbitrarily increasing thresholds with arbitrarily large sums log(p)/p using divergence of reciprocals of primes 1 mod 4. This is an actual balanced construction with pair-dependent divisors, not a claim about the size of an envelope or actual palette.

The squared-distance palette is primitive. Vary the A multiplier through 1,2,3 at a fixed word with B fixed; the second finite difference of squared labels is 8P. All labels are odd, so their common divisor divides P. For any p, choose s whose p orientation is opposite tau. When rho=i, choose v=w=1; the displacement is 2(1-i)g_s-u g_tau, a unit modulo each of the two factors of p since one summand vanishes and the other does not. When rho=1 choose v=1,w=2 and obtain -2g_s-u g_tau with the same property. No p divides every label, so gcd=1.

## Decoder without the canonical pin

Write C=2g_s v-u g_tau for a pin in A after subtracting the shift. Because tau has a zero block, s differs from tau at at least one prime p. At this p, C is divisible by neither Gaussian prime over p: the two summands have opposite orientations, and p>4r^2 excludes p-factors of the nonzero small multiplier.

Fix a B word t. If N(C-2rho g_t w)=N(C-2rho g_t w') then reducing modulo the factor over p dividing g_t gives a linear congruence for conjugate(w-w'), with a nonzero coefficient C times conjugate(2rho g_t). Consequently w-w' is divisible by a Gaussian prime of norm p. Its norm is at most 4r^2<p, so w=w'. Hence every target word is injective at every A pin. This assertion does not require a genericity premise.

Choose s matching tau in each flipped block and using one arbitrarily chosen flip in every zero block. Let D be the product of primes at the differing positions (one per zero block). In each block consider only the k_b-1 positions outside the flip of s; these are canonical for both s and tau. At each such p define it to be bad for v if p divides both coordinates of C. Otherwise C is divisible by pi_p but not its conjugate. Then p divides the actual squared distance N(C-2rho g_t w) if and only if t is canonical at p: the same orientation implies divisibility; the opposite orientation gives nonzero residues at both factors. Therefore a fixed squared label either determines the target flip at a good position or restricts it to the ignored flip of s and the bad positions. With b_b(v) bad positions in block b and one target per word per label proved above, every actual pinned fiber has size at most prod_b (1+b_b(v)). In particular

 K >= n / min_v prod_b (1+b_b(v)).

This is a lower bound on the **actual** full palette K.

The common Gaussian ideal of g_s and g_tau has norm P/D. It divides C, and every bad p contributes the other Gaussian factor over p. Therefore

 prod_{bad p} p | N(C)/(P/D) <= (2r+1)^2 D.

At each considered p, at most one v in U can be bad: if two were, the difference 2g_s(v-v') would be divisible by the conjugate of pi_p, which does not divide g_s, and the norm bound again forces equality. Thus sum_v b_b(v)<=k_b-1. Applying arithmetic-geometric mean separately in each block, then taking the geometric mean over pins,

 min_v prod_b(1+b_b(v)) <= prod_b(1+(k_b-1)/|U|).

If |U| >= c sum_b(k_b-1), this yields K >= exp(-1/c)n, excluding the root scale in that parameter regime. Also, if tau has only one zero block containing a globally smallest prime p_min, choose s to flip there and assume p_min>(2r+1)^2. Now D=p_min, and two distinct bad primes would have product at least p_min^2>(2r+1)^2 D. Hence at most one bad prime in total, giving K>=n/2 even when |U| is fixed. The conclusion does not cover arbitrary sparse multipliers or many zero blocks with unconstrained D. The weighted inequality is a necessary condition in those regimes, not a palette upper bound.

## Independent review and exact tests

anchor-free.js evaluates 384 translation/rotation proposals by distinct difference-vector enumeration at n=12,48,96,192, with blocks p=41..73,1009..1033,1000033..1000117. It computes all mixed labels (not only a chosen witness family) for 10 selected cases. anchor-replay.js independently regenerates the integer coordinates and uses expanded scalar products and complete row/column label sets, no difference-vector deduplication. Its actual output anchor-replay.json independently confirms 108576 mixed edges and 647352 guaranteed prime-edge incidences, primitive gcd, strict subperiod radius and disjointness in every selected case. Every pin in every selected case is injective, even when the coarse selected-prime profile has up to six target words. In each case at least one tested nearest-word multiplier has no bad primes.

| n | best parallel tested K | best orthogonal tested K |
|---:|---:|---:|
| 12 | 123 | 144 |
| 48 | 2223 | 2304 |
| 96 | 8853 | 8896 |
| 192 | 36545 | 36864 |

The small improvement from shifting the canonical word at n=48,96 is against the same fan with a canonical shift, not against an optimal lattice. At n=192 the best shift is canonical. All palettes are far above the target scale. The decoder explains why deleting the canonical pin alone does not solve the problem. Finite experiments do not establish the growing-prime-mass assertion; that comes from the separate construction argument.

Review limitations: proof reread independently of the difference-vector search, and exact numerical replay implemented separately by the same worker; no independent human reviewer or formal Gaussian-factor proof. All Lean checker results are research-only. No root filing or acceptance.
