# The free prime at supports 47, 49 and 51

Use the registered five-repeat hypotheses. At each of the three indicated support sizes there is an additional simple prime, distinct from the eleven fixed source positions, at least 2^E−1:

| total support | E | visited prefix states |
|---:|---:|---:|
|47|116|19,563|
|49|90|23,223|
|51|73|23,848|

The support-45 threshold 163 from SPARE-HEIGHT.md uses its finer classification. In particular at any total support at most 49 in the fixed rank-five case, six distinct simple divisors are at least 2^75−1: five assigned primaries and one further prime.

At support N and with ℓ named noncore simples below 2^63−1, the number of further odd simples outside the known names and the eleven fixed sources is N−24−ℓ. If all those further primes were below 2^E−1, each gives at most E bits to a possible low cofactor of a variable secondary, and at most E units to the binary valuation. The generic eleven-source inequality (including the unrestricted +22 and +26 estimates) is at most 989 plus the valuation sum and the bit length of the seven core primes and the named simples, plus 2E(N−24−ℓ). Whenever this number is at most 3328 the configuration is impossible. The same named cofactor width conditions are checked throughout.

First bound the largest possible valuation-plus-product cost for fixed cardinalities of additional names below 2^56−1 and in the band up to 2^63−1. For each of the 169 exact prefixes, orient every reachable non-root to one of its compulsory simple predecessor factors. A simple predecessor has a unique supplier, so every actual path increases in the resulting forest without branching. Each current tip and each future vertex without a simple predecessor can start at most one path. For each such root and endpoint retain the highest sum of v₂(q+1)+bitLength(q) at each pair of low and higher cardinalities. The finite knapsack over roots is an upper bound for actual choices. Taking the minimum of four separately valid orientations gives initial E bounds 95,73,60 at supports 47,49,51. The computation uses the prior unrestricted result that at least 16 additional simples lie below the 56-bit cutoff and at least twelve simples lie outside the whole named 63-bit universe. All graph labels have their exact simple factors reconstructed. Pairwise coprimality is checked using a complete product and a remainder tree.

For the final three exponents, enumerate the increasing prime prefixes below 2^56−1, as in the 45-support proof but with N−13 available simple primes after the fixed core. Use the already established height minima including the first-stage additional prime, as appropriate. At a prefix of length l with combined valuation v and product bit length B (including the core), at least m=max(0,16−l) additional named primes below the smaller cutoff are still needed. If all unassigned outside primes were smaller than 2^E−1, the largest possible dyadic bound across further extensions is
     
    989+v+B+112m+2E(N−24−l−m).

Indeed adding any more small name costs at most 112 in valuation plus product length, or 126 for a name in the next band, and removes one hypothetical residual-prime contribution of 2E. All three chosen exponents have 2E≥126. A prefix satisfying this bound by 3328 can therefore be closed with all its descendants. Otherwise a low set can end only if the complete remaining abundance ratio can reach one. The finite search first enforces the exact lower ratio and the unspent-tip condition, then the upper bound for all future slots. No compatible ending survives and no node limit is reached at any of the three stated exponents. Both ordinary-integer replays verify each seed separately.
