# Weighted concentration and the singular-factor obstruction

Generation 14, 2026-12-06. Written unconditional deduction, not independently reviewed in Lean, not a proof or a counterexample for the unrestricted Hou–Zeng conjecture. The registered indices remain s>=2, t>=1, p odd prime.

## 1. A moving-row concentration theorem

Put L=log X, u=log L, Y=ceil(2+L/log 2), and choose any moving family T of J distinct positive indices with C_t<=X, where J>=c0 L/u for a fixed c0>0. Thus T is contained in [1,Y]. Put

    d=1+log(Y/J).

Use 2<=s<=K, with integer 4<=K<=u, and fix either target parity e. On the integers of that parity in [X/2,X], let r(n) count distinct odd primes n-F_s-C_t arising from this rectangle.

For every fixed epsilon>0 there is a constant A_epsilon and a set U of at most A_epsilon X K d/u integers in [1,X] such that

    sum_{n outside U} r(n) <= epsilon sum_n r(n).

More precisely, U can be taken as the union of the K-1 translates by F_s of the set of positive integers <=X free of all odd prime factors <=Q, where

    log Q = c log(Y+2)/(A d),     c=log(3/2),

and A is a sufficiently large constant depending only on epsilon (and the absolute constants below). Intersect this union with [1,X]. Consequently at least c1 X K/u distinct targets of either parity have

    r(n) >= c2 J u/(L d).

Constants in the last statement may depend on c0. A threshold below one is interpreted as a positive witness count. For families of positive relative row density J comparable to L, d is bounded: already for any bounded prefix K>=4, at least cX/u targets of each parity in the dyadic interval have at least c'u distinct prime summands. This improves the generation 13 multiplicity lower bound u/log u to u in this dense-family case. The statement for central valuation strata J comparable to L/sqrt(u) retains d comparable to log u, so it does not close their critical-scale gap.

### Proof

Use the no-carry argument of [SPARSE-FIBONACCI-PREFIX.md](../../prescribed-minimum/SPARSE-FIBONACCI-PREFIX.md). With B_t=binom(2t,t) one has 2 C_t=4B_t-B_{t+1}. For any odd prime q, q not dividing C_t implies one of t,t+1 has all base-q digits <=(q-1)/2, by Kummer. Counting complete low-digit blocks shows

    N_q := #{1<=t<=Y : q does not divide C_t}
        <= C Y exp(-c log(Y+2)/log q),   3<=q<=Y.

For clarity: if k=floor(log(Y+2)/log q), there are at most 2(Y+2)/q^k blocks and each has at most ((q+1)/2)^k admissible low-digit strings. The two choices t,t+1 only change the absolute constant. Since (q+1)/(2q)<=2/3 and k>=log(Y+2)/log q-1, the displayed bound follows. Thus the number J_q of exceptional rows within T is bounded by N_q.

We need a reciprocal-prime weighted bound, rather than bounding every term by its maximum at Q. Write v=log Q, and split 3<=q<=Q into the log-scale bands

    v/2^(j+1) < log q <= v/2^j,   j=0,1,...

By Mertens' reciprocal-prime estimate, the sum of 1/q in each such band is bounded by an absolute constant, including the truncated last band containing 3. Since log(Y+2)/log q >= A d 2^j/c,

    sum_{3<=q<=Q, q prime} J_q/(J q)
      <= C (Y/J) sum_{j>=0} exp(-A d 2^j)
      <= C' exp(-(A-1)d).

The last inequality uses d>=1 and Y/J=exp(d-1); for A>=2, the sum is bounded by an absolute constant times exp(-Ad). Hence for any fixed positive epsilon the weighted exceptional-row fraction can be made arbitrarily small uniformly in X,T, by choosing A sufficiently large. Since J>=c0 L/u we have d=O(1+log u), v tends to infinity, and Q<=Y^(1/2) for large X (increase A if needed).

Now fix s. If an indexed witness p+C_t=n-F_s has an odd prime q<=Q dividing n-F_s, either p=q (at most J choices of t per q), or q does not divide C_t and p is in the reduced class -C_t mod q. Brun-Titchmarsh gives at most C X/(q L) such primes p<=X uniformly for q<=Q; here log(X/q) is comparable to L and q-1 comparable to q. Summing the union bound over q and the K-1 indices s gives

    # indexed witnesses with n outside U
      <= K J Q + C (X K J/L) sum_{q<=Q, q odd prime} J_q/(Jq).

Indeed if n is outside U then every possible witness has n-F_s divisible by at least one of the odd primes under consideration. This also bounds the distinct-prime witness mass outside U, because r(n) is no larger than its indexed count. The first term is o(X K J/L).

The first moment from [generation 12](../generation12/README.md) is (1+o(1)) X P_e/(2L) for the indexed count, where P_e counts the pairs with F_s+C_t congruent to 1-e modulo 2. It applies for K<=u since F_K=X^{o(1)}, J tends to infinity, and all but O(sqrt J) selected Catalans are <=X exp(-sqrt J). There are at least KJ/6 parity-eligible pairs. The [collision localization estimate](../../parity-and-distinct-primes/QUANTITATIVE-COLLISIONS.md) shows that the number of unordered equal-shift collisions is O((1+K)^(2/3)), because every collision uses a shift <=3F_K. Their total contribution to the indexed first moment is O(X(1+K)^(2/3)/L)=o(XKJ/L). Thus M=sum r(n) is bounded above and below by positive absolute multiples of XKJ/L. Combining this with the weighted exceptional-row bound, and choosing A large enough, proves the mass concentration inequality.

For the cardinality of U, set W=product of odd primes <=Q. Complete residue blocks bound the number of positive integers <=X coprime to W by X phi(W)/W+W. By Mertens' product bound this is O(X/log Q)+W. Also log W<=Q log Q=o(L), so W=X^{o(1)}. After translating and taking a union over s, we obtain |U|=O_A(X K d/u).

Finally, the second moment estimate in generation 12 (off-diagonal bound inherited from [generation 10](../generation10/README.md)) gives

    sum r(n)^2 << (X H/L)(1+J(K+u)/L)
                << X K J^2 u/L^2,

where H<=KJ counts distinct eligible shifts <=X. The last inequality uses K<=u and J u/L>=c0. This includes the diagonal. Choose epsilon=1/4 above. Within U, all targets with r(n)<tau=c2 J u/(L d) contribute at most tau |U| <= M/4 when c2 is sufficiently small. Thus targets in U with r(n)>=tau and r(n)>0 carry at least M/2 total mass. Cauchy-Schwarz gives their number >= (M/2)^2/sum r(n)^2 >> X K/u, proving the assertion. No lower bound on individual prime-pair correlations was used.

## 2. The same-row singular-factor obstruction

For a nonzero integer a write

    w(a)=product_{q>2 prime, q|a}(q-1)/(q-2).

For any family as above, and any fixed eta>0, at least a fraction 1-eta of its ordered pairs of distinct indices (t,j) satisfy

    w(C_t-C_j) >= c_eta u/d.

Indeed for primes q<=Q, set f_q=(q-1)/(q-2). If q divides both C_t and C_j then it divides their difference. Therefore

    log w(C_t-C_j) >= sum_{q<=Q, q odd prime} log f_q
                     - D(t,j),

where D(t,j)=sum_{q<=Q, q odd prime} log f_q * 1_{q does not divide C_t or C_j}. On uniformly sampled ordered distinct pairs both marginals are uniform on T, so

    E[D] <= 2 sum_{q<=Q} log f_q * J_q/J
          <= 6 sum_{q<=Q} J_q/(Jq).

Here log f_q<=3/q. The weighted exceptional-row estimate above makes this expectation <=eta for sufficiently large fixed A depending on eta. Markov then gives D<=1 except on at most fraction eta of pairs. By Mertens, product f_q over odd q<=Q is comparable to log Q: use f_q=(1-1/q)^(-1)(1+1/(q(q-2))) and the absolute convergence of the latter product. This proves the asserted lower bound, and strict increase of positive Catalans ensures the difference is nonzero.

The universal upper bound w(a)<<u for 0<|a|<=X is recalled from SPARSE-FIBONACCI-PREFIX.md. In particular for J comparable to L the average of w(C_t-C_j) over ordered distinct pairs is of exact order u. This is a genuine obstruction to improving the crude two-prime-sieve sum by treating all distinct Catalan differences as if they had bounded average singular factors.

More explicitly, for J comparable to L and 4<=K<=u, fix either target parity, and let H be the distinct eligible shifts <=X. Then

    sum_{h,h' in H, h!=h'} w(h-h') is of order K J^2 u.

The upper bound is the generation 10/12 weighted short-Fibonacci-block bound, summed over H and T. For the lower bound, remove the O(u) odd Catalans (indices t+1 powers of 2) and at most two Catalans >X/2, leaving a family of size comparable to J. At least K/6 Fibonacci indices in the prefix have parity 1-e. For each such s and ordered pair of distinct remaining Catalan indices, h=F_s+C_t and h'=F_s+C_j are eligible shifts <=X for large X. Their difference equals C_t-C_j. The previous paragraph gives total indexed weight >>K J^2 u. By the already proved global twofold Fibonacci-Catalan shift multiplicity, each ordered pair of distinct shifts is counted at most four times. This proves the distinct-shift lower bound. The proof does not assert that the actual number of prime-pair coincidences is bounded below by its sieve majorant.

## Scope, verification, and remaining gap

The ingredients are the prior no-carry block count and Catalan valuation identity, classical Mertens, ordinary PNT, Brun-Titchmarsh, and the previous uniform two-prime upper sieve with collision localization. The new reciprocal-prime log-band summation replaces the maximum-bound step for first-moment mass; it does not bound the entire support by O(X/u). In particular low-multiplicity witnesses outside U might still enlarge the support. The central-valuation critical scale remains between u/log u and u. These deductions are not Lean formalization and do not address every integer n>4.

The finite audit checks the exact digit implication, binomial identity, exceptional-row bound, product comparison and uniform-marginal union bound; it is regression evidence only, not verification of the asymptotic proof. The full conjecture remains open.
