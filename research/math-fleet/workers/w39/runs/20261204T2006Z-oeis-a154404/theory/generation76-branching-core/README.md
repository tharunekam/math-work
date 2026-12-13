# Many common-core residue classes for empty and protected offset patterns

Generation 76 (December 13, 2026 UTC). Strengthens the written g75 offset theorem at [8e21d04c8a859644170fc3c25eb67e5657661e15](https://github.com/tharunekam/math-work/commit/8e21d04c8a859644170fc3c25eb67e5657661e15), including its inherited g74 common-core construction, g67 moment methods, g65 weighted splitting-prime supply and the original fixed-prefix work at 7bb616d87effcf0616e0467b2e0e0d88d749baed. Preserve their authorship and citations. The new ingredient is a branching, rather than single-choice, normalized sieve contraction. This is a written restricted-prefix deduction, not an unrestricted proof/disproof, not independently reviewed or Lean checked.

## Statement

Fix 0<beta<1 and 0<epsilon<1/2. Let U=log log X, Z=log U. With sufficiently large V0 (allowed to depend on epsilon) and sufficiently small positive constants c,c5, take

    V0<=V<=beta Z,  S log(2S)<=c V^2,  S>=1,
    eta=exp(-c5 V^2/S),  Q=exp(exp(V/2)),  B=exp(exp(V)),
    Y=ceil(3 log X)+5.

For sufficiently large X there exists a common odd squarefree M0, log M0<=C B, independent of the nonempty offset set A subset [0,X/4] and T>=1 with T|A|<=S. As in g75 let n run in [X/2,3X/4], and take the indexed inventory z=F_s+C_t-u, u in A, 2<=s<=Y+1, 1<=t<=T. For any h<=X/4 in the inventory, E_h is its complete indexed equal-shift class, including all cross-offset coincidences.

* At least M0^(1/2-epsilon) distinct residues mod M0 are empty-pattern classes: on either parity refinement at least a proportion 1-O(eta) of the starts have no representation at any n+u in the prefix. Thus on each parity there are at least (1-O(eta)) X M0^(-1/2-epsilon)/8 such starts (integer rounding absorbed in the error).
* For EACH h there are at least M0^(1/2-epsilon) distinct core residues keeping n-h a unit on which, after refining by n=h+1 mod 2, at least (1-O(eta)) X/(4 phi(2M0) log X) starts have their entire indexed prefix representation pattern exactly E_h with the single common prime n-h. On both parities the fraction having ANY prefix representation on each such core residue is O(eta). Summing the disjoint core progressions gives at least c1 X M0^(-1/2-epsilon)/log X starts with precisely E_h. Counts for distinct h are disjoint by the exact pattern, whether or not their residue sets intersect.
* In particular with the consecutive-block and Catalan-gap hypotheses of g75, the empty-block and singleton-at-a-prescribed-position lower counts improve from order X/M0 to at least c2 X M0^(-1/2-epsilon) per parity. No restriction is asserted on representations at t>T. The common tail prime and tail allocation of g75 can still be adjoined; they are not needed for the new core-class counts.

The result is stronger at a fixed constructed core size; we do not claim a globally optimal modulus or density. All asymptotic constants are uniform in allowed A,T,V,S,h, with epsilon and beta fixed. The core here may be different from the g75 core because its lowest splitting-index bin is omitted.

## 1. Weighted splitting supply and analytic conversion

Use the exact normal fields K_k=Q(zeta_(2k),alpha^(1/k)), odd k, alpha=(1+sqrt(5))/2, of g74/g75. Their degrees are between k phi(k) and 2k phi(k); K_k K_l=K_lcm(k,l), root discriminant <=10k^2. The same bin and gcd second-moment argument applies with bins D=2^j S, now 1<=j<=floor(V/200), using odd 2D<k<4D. For V sufficiently large omitting j=0 still leaves a positive constant times V bins. The dyadic splitting count in a bin is >=c x/(D log x) from the first and second moments in g75 Section 1, and its uniform cutoff log x>=A(2H)^16, H=2^floor(V/200) S, is satisfied since log Q=exp(V/2). Assign J(q) the largest qualifying k. Then J(q)>4S, P(q)|(q-1)/J(q), where P(q) is the full Fibonacci pair period, and sum_(Q<q<=B) J(q)/q >= c0 V^2. The deletion of P(q)<=sqrt(q)/log q costs O(H/log^2 Q), using the log-product of the Fibonacci numbers as in g75. Removing one more prime to avoid the possible exceptional conductor costs at most 4H/Q. Keep all remaining primes in ascending order; their product is M0 and log M0<=C B.

For the prime-counting step use the same exceptional-conductor deletion for 2M0 (or 2M0R) and the endpoint range [X/4-1,X] as g75 Sections 2 and 4. Rechecked the source page images of Lagarias--Odlyzko (1.6)--(1.8), p.5, https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5 ; Drappeau--Fiorilli Theorem 1.2 and (1.4), pp.2--3, https://drappeau.perso.math.cnrs.fr/documents/moment1-sw.pdf ; and Montgomery--Vaughan (1.7)--(1.8), p.120, https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2 . The inherited prime counts and two-form upper sieve are uniform over all surviving reduced residues, not only over a residue chosen by a deterministic greedy rule. No independence or lower-bound sieve for two simultaneous primes is assumed.

## 2. Arbitrary fixed moments and a uniform maximal bucket

For protected h, remove the WHOLE class E_h, and put w(z)=prod_(odd p|h-z) (p-1)/(p-2). For the empty case use all entries and w=1. For each fixed integer k>=2 there is C_k independent of all parameters such that on each indexed row (u,t),

    sum_s w(z)^k <= C_k Y.                                      (1)

Here is the higher-moment proof. Each nonzero difference has log(2+|h-z|)=O(Y) by the inventory and offset bounds, uniformly since T=O(V^2). For p>Y^2 dividing it, the reciprocal sum is O(1/(Y log Y)), so ignoring these primes changes w^k by a multiplicative 1+O_k(1/(Y log Y)). For the truncated product, telescope in ascending p. Mertens bounds a partial product to the kth power by O_k(log^k(2p)); the increment at p divides h-z is O_k(log^k(2p)/p). Cassini gives at most four distinct pair states per period with given first coordinate, hence at most 4(Y/P(p)+1) occurrences in a row. On averaging, the incomplete-period error is O_k(log^(k+1)(2Y)/Y). The other sum sum_p log^k(2p)/(p P(p)) converges: in a dyadic block (x,2x] the primes with P(p)<=(2x)^(1/3) divide the product F_1 ... F_floor((2x)^(1/3)), giving O(x^(2/3)/log x) such primes, and the remaining primes gain x^(-1/3) in the denominator. Both dyadic series converge for each fixed k. This proves (1), including repeated shifts as indexed entries. No uniform-in-k constant is needed.

Let a mod m be any partial CRT node, with m a product of earlier core primes; survivors have gcd(a-z,m)=1. Write W for their total weight and A_m=(m/phi(m)) W/Y. At the next prime q, let mu(b) be the fraction of W in bucket z=b mod q when W>0. For EVERY b the unrestricted bucket contains at most 4 S (Y/P(q)+1) indexed entries. Holder over these entries, using the sum of (1) over at most S rows, gives

    mu(b) <= C'_k S (m/phi(m))/A_m (1/P(q)+1/Y)^(1-1/k).       (2)

Since q<=B<Y for all sufficiently large X and P(q)<=q, the incomplete-period term is bounded by 1/P(q). Mertens gives m/phi(m)<=C log q, and all retained primes satisfy P(q)>sqrt(q)/log q. On active nodes A_m>=eta, (2) yields

    mu(b) <= C''_k S eta^(-1) (log q)^(2-1/k) q^(-(1-1/k)/2).

Choose k so 1/(2k)<epsilon/2. Since S<=O(V^2), log eta^(-1)=O(V^2), and log q>=exp(V/2), increasing V0 bounds the prefactor by (3/8) q^(epsilon/2). Consequently on EVERY active node,

    max_b mu(b) <= (3/8) q^(-1/2+epsilon) <= 1/8.               (3)

The last bound holds by further increasing V0. The constants are independent of the chosen residue and the protected class. This is stronger than the old guard that controlled just the single protected bucket.

## 3. Branching normalized contraction

The occupied residues are at most S P(q)<=S(q-1)/J(q), even after arbitrary previous deletions. On an active node call a bucket heavy when

    mu(b) >= J(q)/(2 S (q-1)).

Light occupied buckets carry altogether at most 1/2 of W. In the protected case discard the one bucket b=h mod q; by (3) this costs at most 1/8 of the total. In either case the allowed heavy buckets therefore carry at least 3/8 of W. By (3) their NUMBER is at least q^(1/2-epsilon). Each is a different CRT digit and yields a genuine child node (keeping the protected residual a unit in the protected case).

For every allowed heavy digit b the exact survivor update is

    A_(mq)/A_m = q/(q-1) (1-mu(b))
                <= 1-J(q)/(4 S q),

because J(q)>4S. This uses no independence. If a node is inactive (A_m<eta), choose ANY of the q digits in the empty case and any of the q-1 nonprotected digits in the protected case, both at least q^(1/2-epsilon); A_(mq)<eta Q/(Q-1). Once a path has crossed below eta, the bound eta Q/(Q-1) stays invariant: active children contract and inactive children satisfy that displayed bound.

Initially A_1<=C S by (1) (or directly in the empty case). EVERY path must cross below eta by the last prime; otherwise multiplying the active contractions would give A_M0<=CS exp(-sum J(q)/(4Sq))<eta. The last strict inequality follows by choosing c,c5 sufficiently small relative to the supply constant c0. Hence every final leaf satisfies A_M0<=eta Q/(Q-1). Two different digit paths have different residues mod M0 by CRT. Every internal node has at least q^(1/2-epsilon) children at its next q. Induction over the common prime list therefore yields at least prod q^(1/2-epsilon)=M0^(1/2-epsilon) distinct good core residues. This is a count of different residues, not just different choices of an indexed representative of a colliding shift.

## 4. Conversion to counts of actual targets

For each good residue separately, the analytic conversion in g75 Section 4 applies to this normalized survivor bound. In brief, after a parity refinement every surviving unit competitor has O(X/(phi(2M0)log X)) prime residuals by Brun--Titchmarsh. Nonunit residuals can be prime only when equal to a divisor of 2M0, costing <=SY omega(2M0) starts. This yields relative O(eta) prefix-represented proportion in the empty case. In the protected case the additional protected value has relative proportion O((M0/phi(M0))/log X)=o(eta). On the protected parity the PNT count of n-h is (1+O(1/log X)) X/(4 phi(2M0) log X). The two-form upper sieve bounds the sum of unwanted competitor joint primes relative to this by O(A_M0)=O(eta), with the same negligible nonunit, small-prime and rounding errors as g75. All bounds are per-residue uniform, so summing at least M0^(1/2-epsilon) disjoint progressions preserves the relative errors. For empty patterns the number of starts per parity in each residue is X/(8M0)+O(1); M0=X^o(1) and eta>=exp(-O(V^2)) absorb the rounding. For the protected count use phi(2M0)=phi(M0)<=M0. For the singleton block conclusion, the g75 gap argument supplies c log X singleton shift classes at the designated position and row on each parity. Their exact-pattern sets are disjoint. Summing cancels the logarithm in the per-class count.

## 5. Regression and limits

Run python3 branching_verify.py >branching_result.json. It checks actual Fibonacci pair periods, indexed collision removal, exact integer fourth/eighth-power Holder inequalities, heavy-bucket counts, every allowed heavy digit contraction in visited active nodes, sampled distinct CRT children, independent gcd refilter, and the post-crossing invariant. A deliberately reachable finite threshold and breadth-12 sample keep the test finite; the mathematical induction above is over the full tree. No finite guard failures occurred in this sample; the code would skip and count them, not claim that finite inputs satisfy all asymptotic hypotheses. The finite weights truncate at seven small odd primes, not the full singular factor. The tests do not verify the analytic prime theorems, the asymptotic constants or the full Hou--Zeng statement. Separate analytic review and Lean formalization remain outstanding. No upstream filing is justified.
