# A valuation deficit outside the entire seed-descendant forest

Status: mathematical research with two exact arithmetic replays, not yet a Lean theorem or a registered submission. This bound concerns a larger set than the direct-seed bounds 46 and 50.

Assume a unitary-perfect n, with 53 its unique repeated odd prime, and a=v2(n)=2 mod 4. Write e=v53(n), and let m=262144 (pure) or 786432 (triple), with e an odd multiple of m. Put F=(53^m+1)/2. By the existing stage-2 packet, F divides n, its prime divisors Q are distinct ordinary primes congruent to 1 mod 524288, each at least P=34359738370 (the kernel-checked progression premise). The existing cofactor splitting arguments give at least r=2 roots in the pure case and r=4 in the triple case. Every root has an ordinary child other than 53 by the residual cofactor theorem. The hosted replay of the ordinary successor/cofactor applications is tracked separately; this argument uses the stated mathematical premises.

The unitary product identity is the product of (1+p^v_p(n)) over primes p dividing n, equal to 2n. Each ordinary odd prime is supplied exactly once, counted with multiplicity. Define the children of an ordinary prime p to be the odd prime factors of p+1 other than 53. They are distinct, strictly smaller than p, and have a unique supplier. A seed q in Q already has its supplier in the 53 component, so no ordinary prime can supply it. Thus the full ordinary descendant closure T of Q is a disjoint rooted forest. The binary component supplies 5 because a=2 mod 4; 5 supplies 3. Hence neither 5 nor 3 can belong to T, since each member of T is supplied by either the 53 component or a distinct ordinary parent in T, and the roots exceed P. In particular all p in T are at least 7.

For p in T set b_p=v2(p+1), s_p=v53(p+1); B=sum b_p, V=sum s_p. All b_p>=1. Each root has at least one ordinary child, so B>=|T|>=2r. Multiplying the exact child factorizations and cancelling the product of nonroot vertices gives

    2^B * 53^V = F * E,    E=product_{p in T}(p+1)/p.

Because E<2^B and F<53^m, V<m. For D=m-V>=1 the exact identity becomes

    t = 2^(B+1)/53^D = (1+53^(-m))*E.

We show D>=12, so the 53-adic contribution from outside the entire forest (including the binary component) is e-V >= e-m+12. This is not an upper bound on that outside contribution, and does not solve the problem.

## Finite necessary conditions

Take L=100000, eps=1+53^(-10), tail=(L+2)/(L+1). Since m>=10, 1+53^(-m)<=eps. Recursively enumerate allowable primes p in [7,L], omitting 53. Factor p+1, remove all 2 and 53 factors. Each remaining prime factor must have multiplicity one and already be allowable. Its recursively computed closure must be disjoint from the other children's closures. All factors decrease strictly, so every p in the actual forest below the cutoff must appear in this list. The list is a relaxation, not a sufficiency claim. It has 73 primes. Let Eall be the product of (p+1)/p over the list.

For a fixed D, first bound B by B>=2r and

    1<t<=eps*(8/7)^B.

The upper condition is equivalent to 2*(7/4)^B <= eps*53^D and gives a finite range. Also t<=eps*Eall*tail^B. The first program starts with B=max(2r, bit_length(53^D)-1), which is the smallest B permitted by t>1 and B>=2r, and stops on failure of the monotone upper condition.

The actual subforest on primes <=L is downward closed, so it is the union of the disjoint closures of its maximal vertices. Denote its dyadic width by w and its Euler product by E_small. At least r big vertices are seed roots, each >=P. At most B-w-r other vertices exceed L, since each consumes at least one dyadic unit. Thus w<=B-r and the following interval is necessary:

    E_small <= t <= E_small * eps * ((P+1)/P)^r * tail^(B-w-r).

The first verifier enumerates increasing choices of disjoint closure masks subject to the width and lower-product inequalities, testing the upper inequality at every node. A prefix with product above t or width above cap cannot recover. The second independently factors by trial division and enumerates vertices in increasing order, allowing a vertex only when all its ordinary children are selected and not previously supplied. Its remaining-product pruning is safe: E can grow by at most the product of all remaining factors, while the upper multiplier decreases with width.

Both use fractions for every decision; decimal displays in the first are diagnostic only. They exclude all D=1,...,11 for both r values. At D=12 the first relaxation admits B=68 and the small-root closures of 7 and 487 (width 12), so we stop at the justified bound. This relaxed survivor is not an actual unitary-perfect configuration. The arithmetic replay is independent at the algorithm level, not an independent human review.

## Replay

Run python -I verify.py and python -I independent.py from this directory. Both exited 0. See receipt.json and exact stdout files. No Lean compilation or axiom audit was performed for this new result. Formalize the forest cancellation, recursive closure admissibility and finite interval exclusions before claiming a Lean theorem.
