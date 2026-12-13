# Almost-full-exponent common-core class count by random suffix extension

Generation 77, 2026-12-13 UTC. Builds on the g76 branching-core note at bcc0b9c5ebb32dcdda3638ad7800a85cb37f303c, g75 offset theorem 8e21d04c8a859644170fc3c25eb67e5657661e15, g74 tunable core eedbdd1bf7d11f5bd0f11a788f14e26c6b752a36, g67/g65 moment and splitting-prime supply, and the earlier fixed-prefix result 7bb616d87effcf0616e0467b2e0e0d88d749baed. Preserve original authorship and citations. This is a written restricted-prefix deduction using the inherited analytic inputs; not an independent validation of those inputs or a Lean proof.

## Statement

Use the g76 notation and inventory (including all cross-offset coincidences), S log(2S)<=c V^2, V0<=V<=beta log log log X, eta=exp(-c5 V^2/S), Q=exp(exp(V/2)), B=exp(exp(V)), Y=ceil(3 log X)+5. Fix 0<epsilon<1/2 and 0<delta<1. Decrease c,c5 and increase V0 as needed. Form the same common core M0 of retained split primes in (Q,B], after low-period and exceptional-conductor deletion. Put B*=exp(exp(3V/4)), M*=product of its primes <=B*, D=M0/M*. Both are independent of offsets and protected shift.

For each empty or protected equal-shift pattern there are at least M*^(1/2-epsilon) early residues modulo M* with normalized competitor mass <=2 eta^2. For EACH such residue, at least 1-O(eta) of all D suffix refinements (empty case) or of all phi(D) suffix refinements keeping n-h a unit (protected case) have normalized mass <=eta. The protected exact-class and empty-block conclusions of g76 apply on every such final residue. Consequently their numbers of distinct full core classes are at least

    (1-O(eta)) M0 M*^(-1/2-epsilon)                (empty)
    (1-O(eta)) phi(D) M*^(1/2-epsilon)             (protected),

and the latter is >= c M0 M*^(-1/2-epsilon) exp(-V/4) for large V. In particular BOTH counts are >= M0^(1-delta) for sufficiently large V0 depending on delta. The improvement is at the same full common modulus, rather than a claim of globally optimized density; contracting only to M* would already give the corresponding smaller-modulus target counts. The new information is that almost all allowed later refinements of each selected early class preserve the normalized guard at the looser tolerance eta.

## 1. Split supply in an early subinterval

The proof of the weighted split-prime supply in g75/g76 works unchanged for the interval (Q,B*], since log log B* - log log Q=V/4 and there are a positive constant times V index bins (j>=1). The uniform Chebotarev cutoff is unchanged; the total deletion cost from low-period primes and at most one conductor prime is still O(H/log^2 Q+H/Q), with H=2^floor(V/200) S. Thus the early sum J(q)/q is >=c' V^2. Apply the g76 branching proof to only these primes with threshold eta^2. The maximal bucket bound in its section 2 still holds, since log(eta^-2)=O(V^2). The g76 heavy-digit recurrence contracts by at least J(q)/(4Sq), and the product forces a crossing of eta^2 by the last early prime after decreasing c,c5. The post-crossing bound eta^2 Q/(Q-1)<=2 eta^2 holds. This supplies at least M*^(1/2-epsilon) different good early residues. All g76 hypotheses for the early contraction continue to hold; it does not require that the last prime equal B.

## 2. Exact suffix expectation identity

Let m be the product of primes already processed, let a mod m be any node extending a good early class, and keep all competitors z with gcd(a-z,m)=1. As before, remove the ENTIRE indexed class E_h in the protected case. Define W=sum w(z), W_b=sum of surviving weights in bucket z=b mod q, and

    A_m = (m/phi(m)) W/Y,     A_{m,b}=(m/phi(m)) W_b/Y.

For a new suffix prime q, digit b gives exactly A_{mq} = q/(q-1)*(A_m-A_{m,b}). In the empty case choose the digit uniformly among all q, giving E[A_{mq}|a]=A_m, exactly. In the protected case choose uniformly among the q-1 digits different from h mod q, giving the EXACT formula

    E[A_{mq}|a] = A_m + (q A_{m,h mod q}-A_m)/(q-1)^2.           (1)

No independence of surviving shift entries is needed. The choices are uniform independent CRT digits, conditional on the earlier node. This identity remains valid even if W=0, without division by W and without an active-node guard.

The row second moment and Cassini bound from g75 imply, without restricting to active nodes,

    A_{m,h mod q} <= C S log q sqrt(1/P(q)+1/Y)
                   <= C' S (log q)^(3/2) q^(-1/4).

Here all processed primes are smaller than q, so m/phi(m)<=C log q; all retained primes satisfy P(q)>sqrt(q)/log q, and q<=B<Y for large X. The bound is on the absolute normalized bucket mass, not on its fraction of W. Thus the conditional drift in (1) is bounded ABOVE by C S (log q)^(3/2) q^(-5/4), uniformly in a. Summing even over all integers q>B* gives a total upper drift O(S (log B*)^(3/2) B*^(-1/4))=o(eta^2) uniformly in allowed S,V as V0 increases. This follows from the integral test and eta^-2<=exp(O(V^2)). The same argument applies to any subset of suffix primes in (B*,B] satisfying the retained period lower bound, whether or not they have the split-prime property. Exceptional-conductor avoidance remains a separate requirement for the analytic conversion.

Iterate the conditional expectations: for each good early residue, E[A_M0]<=2 eta^2+o(eta^2), both empty and protected. By Markov, P(A_M0>eta)<=O(eta). Every sampled suffix digit vector corresponds to a distinct final CRT class. In the protected case all refinements keep n-h a unit. This proves the claimed proportion of good suffix refinements per early class. Distinct early classes have disjoint refinements.

## 3. Class count and analytic conversion

Mertens' product gives phi(D)/D >= product_(B*<p<=B)(1-1/p) >= c log B*/log B=c exp(-V/4). The split-prime count in g75 on (B/2,B] using bin j=1 gives >=c B/(S log B) retained primes, after the low-period and conductor deletion; hence log M0>=c B/S. Meanwhile log M*<=C B*. Therefore

    ((1/2+epsilon) log M* + V/4 + O(1))/log M0
        <= C S B*/B + O(S(V+1)/B) -> 0

as V increases, uniformly for S=O(V^2). This proves M0^(1-delta) distinct classes for either pattern. In every good class the analytic conversion in g75 section 4 and g76 section 4 applies with A_M0<=eta. On either parity refinement the empty-pattern proportion is 1-O(eta); on the protected parity there are (1-O(eta)) X/(4 phi(2M0) log X) starts with precisely E_h sharing the prime n-h. Since all classes for a prescribed pattern are distinct, one obtains lower bounds c X M*^(-1/2-epsilon) for empty starts of each parity and c X exp(-V/4) M*^(-1/2-epsilon)/log X for each protected class (using phi(M0)<=M0). Under the g75 gap hypotheses the sum over c log X singleton classes at a prescribed position gives c X exp(-V/4) M*^(-1/2-epsilon) starts of each parity. The full-modulus exponent statement likewise gives lower bounds c X M0^(-delta) and c X M0^(-delta)/log X respectively, with the latter logarithm removed by summing the singleton classes.

## 4. Review and regression scope

Checked the internal g76 higher-moment guard and branching recurrence against the g75 row bound: the Holder factor S, normalization, J>4S guard, and post-crossing invariant are consistent. The new suffix estimate needs only the earlier second moment, not higher moments beyond the early branching input. The proof uses the inherited unconditional effective Chebotarev, exceptional-conductor deletion, PNT in progressions and upper sieve as stated and cited in g74/g75; it does not separately certify those external results or constants. References: Lagarias--Odlyzko https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5 ; Drappeau--Fiorilli https://drappeau.perso.math.cnrs.fr/documents/moment1-sw.pdf ; Montgomery--Vaughan https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2 .

Run python3 suffix_verify.py >suffix_result.json. The regression enumerates every allowed suffix vector for 12 finite inventories (including a negative shift and a colliding indexed class), checks both forms of the conditional expectation and compares the final mean with a separate direct product of per-entry survival factors. Direct gcd refiltering, CRT distinctness and exact Markov counts are tested. Weights are truncated and no asymptotic estimates or prime-distribution theorems are tested. Source and result hashes are in RECEIPT.json. No statement is made about Catalan rows beyond T, no independent external analytical sign-off or Lean verification has occurred, and no upstream filing is justified.
