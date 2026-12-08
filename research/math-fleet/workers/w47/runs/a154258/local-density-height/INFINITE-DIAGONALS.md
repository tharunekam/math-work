# One admissible family comprising infinitely many complete Fibonacci diagonals

Fix a supported class a modulo even M, an eligible pair (s0,t0), and one nonnegative c0 as in DIAGONAL-PRIME-CLUSTERS.md. There exist infinitely many pairwise distinct offsets c_i and an infinite arithmetic progression of indices T_i for each offset such that all the shifts
\[
 \mathcal H=\bigcup_{i\ge0}\{F_{2t+c_i}+F_t^2:t\in T_i,\quad t\ge2\}
\]
are eligible, agree with the seed modulo M, and simultaneously omit a residue modulo *each* prime p not dividing M. In fact for sufficiently large p at least a constant times p/log p residues are omitted by the **entire infinite union**. The offsets and progressions are selected once, independently of k, p, or any eventual choice of shifts. This is a strengthening of the single-diagonal conic argument. The absolute size and sparsity of the constructed offsets can be very large.

## Construction and the uniform finite-field count

Write π(q) for the Fibonacci pair period and D_c=1+5F_c−5(−1)^c, a nonzero integer. Fix L0 divisible by 6, π(M) and π(p) for every prime p dividing 30D_(c0). Choose B≥8 larger than all primes dividing 30MD_(c0). For i≥1 put P_i=max(B, 2^(2^(i+8))). Choose increasing nonnegative c_i>c_(i−1) congruent to c0 modulo 6, π(M) and all π(p) for primes p≤P_i. Let T_i consist of the indices t≡t0 modulo lcm(L0, all π(p) for p|30D_(c_i)); take T_0 from L0. Each progression fixes the parity of t and preserves both Fibonacci residues modulo M. All requirements in the construction at each index are finite. For p≤P_1 each offset has the same Fibonacci value as c0 and agrees with c0 itself modulo π(p); thus every corresponding shift is attained by the base diagonal with t≡t0 modulo L0, including at the exceptional base primes, since T_i is a subset of T_0.

If p>P_1, let j be the number of positive indices with P_i<p. Every index i>j has c_i≡c0 modulo π(p), so its shifts are covered by the base row's local conic; the formula for D also agrees, since c_i−c0 is even. At most j initial rows are additional. A row with D_(c_i)=0 modulo p takes a *single* shift value, because its own index progression freezes the state modulo p. Such rows remove at most j possible omitted residues. Every remaining row, including the base, must satisfy
\[
 \chi(x^2-d_i)\in\{0,\chi(5)\},\qquad x=5h+2(-1)^{t_0},\quad d_i=4D_{c_i}\ne0 .
\]
The affine variable x is common to all rows. Merge equal d_i in the prime field, leaving 1≤r≤j+1 distinct nonzero constants. For σ=−χ(5), count x with χ(x²−d_i)=σ for all r. The product of the r factors (1+σχ(x²−d_i))/2 is the desired indicator except where some polynomial vanishes. At those at most 2r points the product has absolute value ≤1. Each nonempty product of m distinct quadratics is squarefree of degree 2m, because p is odd and the nonzero constants are distinct. The multiplicative Weil bound gives absolute complete character sum at most (2m−1)√p. Expansion therefore yields the lower bound
\[
 p/2^r-2^{-r}\sum_{m=1}^r {r\choose m}(2m-1)\sqrt p-2r
 \ \ge\ p/2^r-r\sqrt p-2r.
\]
The underlying bound is Lidl and Niederreiter, *Finite Fields*, second ed., Theorem 5.41 (also stated in the Electronic Journal of Combinatorics 19(3), article P35, Section 3). After removing the at most j exceptional individual shifts, every remaining x gives a missing value of h. As P_j<p for j≥1, 2^r≤2^(j+1)≤(log_2 p)/128 and r≤1+log_2 log_2 p. The displayed lower bound minus j is positive throughout p>P_1 and is ≫p/log p. For a direct coarse positivity check, put u=log_2 p≥512: r≤u, 2^r≤u and u²+3u²/√p<√p for u≥512. At primes dividing M every chosen form instead already has the same reduced value. Replacing P_i by a faster sequence gives, for example, ≫p/log log p omitted residues for all sufficiently large p.

## Consequences for actual primes

Every set of distinct values from this infinite union gives an admissible tuple of forms Mz+C−h. Consequently the lower bound ≫Y/(log X)^k in the short interval theorem applies to *any* k distinct values from the whole union, even when selected anew at each X, with h≤X/4. The uniformity of Maynard's Theorem 3.4 depends on the fixed coefficient and the intercept size, independently of the identity of the selected rows. If both index lists are pairwise distinct, all the prime representations are matched in the original sense. In particular pick any desired k different rows and select one position per row, moving forward to avoid the finitely many preceding indices, ordinary indices, and shift values. Then one obtains m actual primes from m different diagonal offsets as well as different values of each index. With fixed target positions, the CRT completion in DIAGONAL-PRIME-CLUSTERS.md gives m *consecutive* primes from different offsets in every sufficiently long short interval. For any fixed k rows, a near-maximal matching is possible too: each row has a candidate in its last O(1) lattice slots below X/4 and, at the i-th selection, each previous pair forbids at most three slots (one for each collision in t, s or h). Using the last 3k+1 slots makes the constants depend only on the selected rows, k and the seed. Every selected s is log_α X+O(1) and every selected t is (log_α X)/2+O(1).

The multirow argument establishes no universal primality assertion for an individual n. Its large-prime input is a proved character-sum theorem; its passage from admissibility to actual primes is Maynard's proved short-interval theorem. The separate verified finite computations in this directory concern the single-diagonal identities.
