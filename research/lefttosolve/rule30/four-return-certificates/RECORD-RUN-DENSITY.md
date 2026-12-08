# Even dyadic records and the upper Banach density of first-wrap agreements

Let G be the set of positive circumferences n such that the center of the one-black-cell Rule 30 ring of length n agrees at time n with the center of the infinite one-black-cell evolution. Let u_j(t) be the bit j places west of the rightmost front at time t. In particular u_0(t)=1, u_j(t)=0 for j<0, and u_j(0)=0 for j>0. Write e_r for the least j for which u_j(2^r) differs from u_j(0), and set

    M = {i ≥ 1 : 2i = e_r for some r ≥ 0}.

Here d*(S) denotes the upper Banach density of S in the positive integers, using the supremum of the fractions in intervals of a common length and then letting that length tend to infinity. Then

    2 d*(G) + d*(M) ≤ 1.

In particular, if M contains arbitrarily long consecutive intervals, G has zero upper Banach density. This criterion requires no positive asymptotic density of M. The criterion and inequality concern the actual singleton initial state on the line and rings.

## Phase and finite-width profiles

The right-moving recurrence is u_j(t+1)=u_j(t) XOR (u_(j−1)(t) OR u_(j−2)(t)). Each finite prefix evolves by a triangular permutation of power-of-two order. Inductively, a row prefix of period P supplies the next bit with a P-periodic increment. The resulting new prefix has period P or 2P. Each coordinate therefore extends continuously from nonnegative times to the 2-adic integers with normalized Haar probability. The leftmost front shows that e_r exists, since u_(2·2^r)(2^r)=1. Prefix agreement through site e_r−1 repeats after 2^r at every time. At e_r the increment is consequently unchanged by this translation and the bit toggles at every time. Thus u_(e_r) depends only on the phase modulo 2^(r+1), and adding 2^r complements its value. These facts also give e_(r+1)>e_r.

Use the half-circumference phase s, so that for i≥1,

    A_i(s)=u_(2i−1)(s+i−1),    B_i(s)=u_(2i)(s+i−1).

Set A_0=0 and B_0=1. In the merged DiagonalReturn notation this is profile(s−1) for positive integer s. The two-track map F takes the profile at s to the one at s−1. Its other coordinates obey

    A'_i = A_i XOR (A_(i−1) OR B_(i−1))
    B'_i = B_i XOR (A'_i OR B_(i−1)).

The usual first-wrap identity gives no positive odd circumferences in G. If 2m belongs to G, then A_i(m)=0 through i=m. Both features follow from the established first-wrap characterization and finite profile binding. At every width L, up to the finitely many m<L, those m lie in the clopen set where A_0 through A_L vanish. This set is periodic on integer phases, so its ordinary density is also its upper Banach density. The decreasing limit of the Haar measures of these sets is α=µ(E), where E is the closed event that every A_i vanishes. Consequently 2d*(G)≤α. The factor two converts from half-circumferences to all positive circumferences.

## What a positive intersection requires

Suppose the profiles at s and s−d both lie in E, d≥1. At phase s the B sequence cannot contain the length-d word consisting of a 1 and then d−1 zeros. To see this at an arbitrary start x≥1, compare with the all-zero interior profile. In the backward dependence cone of A_(x+d) after d applications of F, the initial A entries vanish, and the initial B entries that matter are x through x+d−1. The B entry at the upper endpoint x+d does not enter the last A output. The perturbation at x gives the pair (1,1) at x+1 after one update. At each succeeding update the next site at the advancing edge similarly becomes (1,1). Information from strictly west of x travels at most one site per update and cannot reach x+d in d updates. The final A_(x+d) is 1, contradicting the assumed return. This argument works also at d=1.

For each i in M write 2i=e_r. B_i(s) depends on the first r+1 binary digits of s and is complemented when its r-th digit is flipped with the lower digits fixed. This property survives the coordinate-specific constant shift i−1. Inducting on increasing r proves that every finite family of B_i over distinct i in M consists of mutually independent fair bits under the **unconditional** Haar law.

Write η=µ(E∩(E+d)). If there are N pairwise disjoint length-d intervals wholly in M, the N B words are independent. Each equals the forbidden word with probability 2^(−d). Hence

    η ≤ (1−2^(−d))^N.

In particular, positive η implies that only finitely many starts of full length-d blocks in M are possible. Infinitely many starts would give infinitely many disjoint blocks by greedy selection.

## Densities and record spacings

For α>0 let q=floor(1/α). The q+1 consecutive translates of E have measures summing to more than one. Some two have positive intersection, so the preceding result applies at a lag 1≤d≤q. Beyond a finite initial segment, every d consecutive half-sites therefore contain a site outside M. Partitioning any long interval into blocks of d gives

    d*(M) ≤ 1−1/d ≤ 1−α.

For α=0 the bound d*(M)≤1 suffices. Combining the two bounds proves the stated inequality. If arbitrarily long consecutive blocks occur, d*(M)=1 and α=0.

If there are infinitely many odd records, independently each odd-record gate on A cuts the Haar mass by a factor of two on its new digit and α=0. If α>0, all sufficiently late e_r are even. The same missing-site estimate then gives, uniformly in sufficiently late starting ranks,

    liminf_(k→∞) inf_(r≥r₀) (e_(r+k)−e_r)/(2k) ≥ 1/(1−α).

For α=1 the conclusion of the fixed-lag argument would force M finite, contradicting that e_r is infinite and eventually even. Finally, liminf e_r/(2r)=1 is another sufficient condition for α=0. With finitely many odd records, at endpoint floor(e_r/2) the number of sites in M is r+O(1), and that lower slope forces d*(M)=1. With infinitely many odd records the preceding halving argument already applies.

## Scope and verification

This develops the earlier all-white-section and dyadic record/long-run criteria in this research series. Eric Rowland's right-diagonal periodicity work is the prior source on Rule 30 records. The proof above uses no empirical extrapolation of the record list. The actual long-run condition on M, the unconditional zero-density statement for G, and the true center's frequency remain open in this packet. Even conditional zero density of G supplies just one of the two estimates in the proposed H2 reduction. Signed balance of the ring diagonal remains a separate premise.

A scalar replay, record-run-density.js, checks the physical phase convention at 27,621 sites, 320 propagation cases at lags 1 through 80, and the exact uniform joint law of the four even record coordinates below rank 10 through one complete 1,024-phase window. The all-ranks argument is given above. The existing first-wrap sources supply the finite physical bridge; this new density comparison is a paper proof.

[Eric Rowland, Local nested structure in rule 30](https://ericrowland.github.io/papers/Local_nested_structure_in_rule_30.pdf)
