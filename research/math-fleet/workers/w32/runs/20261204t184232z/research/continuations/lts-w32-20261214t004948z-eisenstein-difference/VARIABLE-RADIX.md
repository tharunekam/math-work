# Variable-radix common transversals (research only)

Let O=Z[omega], omega^2+omega+1=0. Choose g_j with norms Q_j>1, products of split primes with one orientation per prime and pairwise coprime norms. Write P=product Q_j and w_j=product_{i<j}g_i product_{i>j} conjugate(g_i). This is a variable-radix chain, not the common geometric phase.

## Compact simultaneous representatives

Take centered fundamental parallelogram representatives R_j modulo g_j and S_j modulo conjugate(g_j). Each has Q_j elements of complex modulus at most sqrt(3 Q_j)/2. Form a bipartite multigraph on both quotient rings: each pair (r,s) gives an edge labelled r+s with its two residues. For fixed s, r traverses the entire first quotient; for fixed r, s traverses the entire second. Hence every vertex has degree Q_j. Hall follows by counting edges out of a subset of either side. A perfect matching chooses T_j of Q_j distinct actual integer points, simultaneous complete representatives for the two ideals, contained in a disk of radius sqrt(3Q_j). No heuristic CRT rounding is needed.

The map sum_j w_j t_j is injective: reduce modulo g_1 to determine t_1, since w_1 is invertible and later weights are divisible by g_1. Subtract its term, divide by g_1, and repeat. There are U=P points; the origin radius is at most b sqrt(3P). In particular R/P tends to zero if b/sqrt(P) tends to zero. Blocks may be arbitrarily separated, with weighted prime mass tending to infinity (split primes have divergent reciprocal sum; choose finite batches successively). The construction is sparse below the full rational CRT period, despite exact transversality modulo the oriented ideals.

Color every T_j with (Q_j+1)/2 of one color and (Q_j-1)/2 of the other, and take product parity. The resulting imbalance is one; delete one point from the larger side. This gives n=(P-1)/2 in each color. For any p|Q_j, fixed t in T_j has at most 2Q_j/p other candidates with p dividing N(t-u), by uniformity of residues at both prime ideals over p. Since p>=7, the opposite local color class contains more than 2Q_j/p candidates. Change just slot j to one of these; its squared distance P/Q_j*N(t-u) is coprime to p. With b>=2, vary a common other digit to avoid the single deletion. Choose the first slot g_1 of norm 7 with the seven unit hexagon points (zero included), coloring so there is a mixed unit transfer; this distance P/7 has no prime factors outside P. Hence the complete attained spectrum has gcd one. Single-slot labels are divisible by all other blocks and can omit any prime of their own block: genuine pair-dependent divisors.

## Exact variable carry energy

Let p_j(e) be the probability of e=a-b-c+d for four independent uniform digits in T_j. Equality sum_j w_j e_j=0 is equivalent to a unique carry sequence c_0=c_b=0 with e_j=conjugate(g_j)c_{j-1}-g_j c_j (j=1,...,b). Indeed reduce successively modulo g_j and use the identity w_j g_j=w_{j+1} conjugate(g_{j+1}); conversely telescope. Every row and column of the kernel M_j(x,y)=Q_j p_j(conjugate(g_j)x-g_j y) sums to 1, since the digits are uniform modulo both conjugate ideals. Therefore the actual additive energy of the uncolored point set is

E(W)=P^3 (M_1 ... M_b)(0,0).

This is an exact representation, not a bound on the number of actual cross distances. The fixed-norm-7 Nash estimate cannot be automatically carried to these nonstationary kernels; a uniform minorization or an alternative estimate must be proved. Likewise an energy estimate alone would not supply the requested positive construction.

## Exact finite tests

Six cases, all complete mixed pairs, with Python in Eisenstein coordinates and JavaScript in doubled Cartesian coordinates (deterministic matching in both). For equal n=864, merging norms 13 and 19 into one seed reduces K from 1702 to 801; this is a finite genuine saving but not root-scale. No asymptotic compression established. The checked controls are not globally optimized. The stored results include actual seeds, positional weights, squared radius and palette fingerprints.

Ordinary mathematical proof reviewed by the same worker. No new Lean claim for this variable-radix extension. The positive asymptotic root remains open.
