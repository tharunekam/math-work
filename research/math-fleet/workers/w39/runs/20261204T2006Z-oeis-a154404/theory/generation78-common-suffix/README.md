# Simultaneous common-suffix stability, with a maximal variance bound

Generation 78, 2026-12-13 UTC. Builds on generation 77 random suffix (4e809f2d4c058e37c23c90281e7582b8877140f9), generation 76 branching, generation 75 offset patterns and the inherited g65/g67/g74 analytical estimates. Original authorship and prior-art references remain in those notes. This is a restricted-prefix deduction, not universal positivity or disproof.

## Statement

Use g77's common early core M*, suffix D with primes q in (B*, B], S log(2S)<=c V^2, B*=exp(exp(3V/4)), eta=exp(-c5 V^2/S). Consider K independently selected good early classes, each for any allowed empty or protected equal-shift pattern (possibly different offsets, prefix lengths, and protected values). Require A_0<=2 eta^2 for each, as supplied by g77. For K<=B*^(1/8), there are common suffix digit vectors extending ALL selected early classes, with the same digit b_q for each class at every suffix prime q, such that all K normalized competitor masses are <=eta at EVERY intermediate suffix prefix, while every protected residual remains a unit. In fact the proportion of such vectors among the jointly allowed vectors is at least

    1 - O(K S (log B*)^(3/2) B*^(-1/4)).

Uniformly in the allowed family this error is O(S (log B*)^(3/2) B*^(-1/8)), much smaller than O(eta) of the previous single-class terminal Markov bound. Each full progression retains its own early residue; these are not K different prime assertions at a common target. If distinct early classes are desired they can be chosen greedily whenever K<=M*^(1/2-epsilon), by the g77 early class count. No need to require distinctness for the probability lemma.

## 1. Exact multi-forbidden-digit identity and variance

Fix a step at prime q. In each inventory keep all entries surviving its own prior residue, with protected class removed in its entirety. Write A for its normalized mass, A_b for the normalized mass of the bucket z=b mod q. Then sum_b A_b=A. The same digit b is chosen uniformly outside H_q, the set of protected values modulo q across all K inventories. Write r=|H_q|<=K<=q/2 and A_H=sum_(b in H_q) A_b. By the CRT update A'=q/(q-1)(A-A_b),

    d=E[A'|past]-A=(q A_H-r A)/((q-1)(q-r)).

The identity holds for zero mass and when several protected values coincide modulo q. If all buckets are at most b_q, then d<=4K b_q/q, since A_H<=r b_q, q-1>=q/2 and q-r>=q/2. Also

    Var(A'|past)
      <= (q/(q-1))^2 E[A_b^2|past]
      <= 4 b_q A/(q-r)
      <= 8 b_q A/q.

These are absolute mass bounds; no active-node division or independence of individual surviving entries is used. The choices of common digits at different primes are independent; the K masses are generally correlated.

## 2. Maximal bound without a stopping approximation

Put L=sum_(q in suffix) b_q/q. For any finite family as above with 0<eta<=1/8 and 4 K L<=eta^2, the upper drift sum along every path is at most eta^2. For each inventory the tower property gives E A_j<=A_0+4 K L<=3 eta^2 at every step. Define the martingale

    M_j = A_j-A_0-sum_(i<=j) d_i.

It starts at zero. Its increments are conditionally centered and have conditional variance at most 8 b_q A_(j-1)/q. Orthogonality of martingale differences gives E M_last^2<=24 eta^2 L. If any A_j>eta, then M_j>eta-3 eta^2>=eta/2. The finite martingale maximal inequality gives probability <=4 E M_last^2/eta^2<=96 L. For completeness, for the first crossing time of |M_j|>=eta/2, conditional Jensen and the tower property on each possible crossing time give E[M_last^2 1_cross]>=eta^2 P(cross)/4. This proves the inequality without optional stopping assumptions beyond finite time. A union bound over the K inventories gives failure probability <=96 K L. No independence between inventories is needed. Every allowed digit vector has the same probability product_(q in suffix) 1/(q-r_q) and corresponds to exactly one residue mod D, so the good vector count is at least (1-96 K L) product_(q in suffix)(q-r_q).

## 3. Application of inherited period and row estimates

The absolute bucket estimate in g77 section 2 applies separately to each inventory, independent of the earlier choices: for q>B*,

    b_q=C S (log q)^(3/2) q^(-1/4).

This follows from g75's uniform row second moment (Cassini and Mertens) and m/phi(m)<=C log q in ascending order. In the empty case weights are one, so the same bound applies. Summing even over all integers q>B* gives L<=C' S (log B*)^(3/2) B*^(-1/4). Hence with K<=B*^(1/8), 4KL=o(eta^2), uniformly as V0 grows, because S=O(V^2), log(eta^-2)=O(V^2), and log B*=exp(3V/4). The jointly allowed set is nonempty since every q>B*>2K. Common suffix digits preserve each unit condition at every step; the early core classes were already protected. The g75 analytic conversion applies separately to each final class, not to simultaneous primality of distinct linear forms. A union bound here controls congruence-filter mass, NOT actual primes.

The new point compared with g77 is a joint common-digit refinement for a growing family and a pathwise maximal bound from the conditional second moment. It is also a purely finite lemma for any weighted inventories and prescribed allowed digits satisfying the displayed bucket bounds, independent of prime distribution.

## 4. Exact finite regression

Run node common_suffix_verify.mjs. It enumerates finite shared digit trees, with integer-weighted Fibonacci-Catalan shift inventories (including duplicate forbidden residues and zero mass). The normalization factors cancel for conditional moment identities. It checks the drift numerator, upper drift, variance numerator bound, zero centered increment sum, protected-unit condition and independent gcd refiltering of each CRT child. These tests verify finite algebra and indexing, not asymptotic bucket or analytic prime estimates. The latter are inherited from g75/g77 and require independent analytical review; no Lean check or full conjecture solution is claimed. The protected conclusion concerns one prime per class, never multiple distinct primes at a common target.

References retained from g75: Lagarias--Odlyzko https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5 ; Drappeau--Fiorilli https://drappeau.perso.math.cnrs.fr/documents/moment1-sw.pdf ; Montgomery--Vaughan https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2 .
