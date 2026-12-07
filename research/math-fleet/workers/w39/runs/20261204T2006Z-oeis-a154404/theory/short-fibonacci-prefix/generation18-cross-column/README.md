# Cross-Fibonacci singular weights and common-index central strata

Generation 18, 2026-12-07 UTC. Written unconditional deduction from the prior W39 analytic estimates, not a formal Lean proof and not independently analytically reviewed. The full Hou–Zeng conjecture remains open.

## 1. Exceptional factors in cross-column differences

Put L=log X, u=log L, Y=ceil(2+L/log 2). All constants below are uniform as X tends to infinity, except dependence on fixed parameters. For d nonzero define w(d)=product over odd primes q dividing d of (q-1)/(q-2).

Let A and B be nonempty families of Catalan indices with C_t<=X. Write J_A=|A|, J_B=|B|. Assume for both families that the proportion of rows missed by an odd prime q (meaning q does not divide C_t) is at most C exp(Delta-c u/log q) for 3<=q<=Y, with Delta>=1 and fixed positive C,c. We may decrease c to at most 1/2. Generation 14 gives this for J>=c0 L/u with Delta=1+log(Y/J); generation 15 gives it with Delta=1 for any nonempty union of complete central binary-weight strata in a fixed central window, because its normalized bound holds for each such stratum and hence for their union. For two families use the larger Delta and constants valid for both. See [generation 14](../generation14/README.md) and [generation 15](../generation15/README.md).

Fix distinct registered Fibonacci indices s,r with F_s,F_r<=X. Set a=F_s-F_r, d=a+C_t-C_j, and independently sample t,j uniformly from A,B (only the marginal miss bounds are used; no independence across primes is assumed). For d nonzero let R(t,j) be the product of (q-1)/(q-2) over odd primes dividing d but not a; set R=0 when d=0. Then w(d)<=w(a)R for d nonzero. Every prime counted by R misses at least one of C_t,C_j, since otherwise q would divide a.

For 3<=Q<=L^2 the product of factors of w(d) over q>Q is <=C1 u/log Q, uniformly for 0<|d|<=2X. Indeed the part up to L^2 is bounded by the Mertens product ratio, since (q-1)/(q-2)=(1-1/q)^(-1)(1+1/(q(q-2))); the part above L^2 has logarithm O(log(2X)/(L^2 log L^2)) by summing log q over distinct prime divisors. In particular R<=C2 u.

For 3<=Q<=Y set A0=c u/log Q. If A0>=1, the expected log of the part of R from primes <=Q (defined to be zero when d=0) is at most
    C3 exp(Delta) sum_{3<=q<=Q, q prime} q^(-1) exp(-c u/log q)
    <= C4 exp(Delta-A0).
Here log((q-1)/(q-2))<=3/q. For the second inequality use the bands log Q/2^(i+1)<log q<=log Q/2^i. The reciprocal-prime sum in each band is O(1), by Mertens including the last truncated band, and the exponential is at most exp(-A0 2^i). The sum of these bounds is O(exp(-A0)).

Choose a fixed sufficiently large B0 so that B0>=2C1/c and B0>=C2 log(3)/c. For 2 B0 Delta<=y<=C2 u put A0=y/B0 and log Q=c u/A0. Then 3<=Q<=Y for large X, A0>=2 Delta, and the part of R above Q is <=y/2. Hence R>=y implies the log of its small-prime part is at least log 2. Markov's inequality gives
    Pr(R>=y) <= C5 exp(Delta-y/B0) <= C5 exp(-y/(2B0)).
For y>C2 u the probability is zero. This proves, by integrating the tail, E R^k <<_k Delta^k for every fixed positive integer k (with constants also depending on C,c). In particular
    sum_{t in A,j in B,d != 0} w(d)^k <<_k J_A J_B Delta^k w(a)^k.       (1)

The point is that the large common small-prime factors of the Catalans are no longer paid for at a cross-Fibonacci difference unless they also divide the Fibonacci difference.

## 2. Summing across columns

Take 2<=s,r<=K, K>=4, with K<=u. For fixed s, generation 10 equation (1), applied at the auxiliary size 2^K with b=F_s, gives
    sum_{2<=r<=K,r!=s} w(F_s-F_r)^k <<_k K+log(2K)^k <<_k K.
The constants here do not depend on X or s. The bound F_r<=2^K ensures the size hypothesis. Sum (1) to get
    sum_{s!=r,t in A,j in B,d!=0} w(d)^k <<_k K^2 J_A J_B Delta^k.      (2)
This separates the cross-column term from the much larger possible same-column singular weight.

For each fixed ordered s!=r there is at most one pair (t,j) with d=0. Indeed the positive difference |a| equals C_large-C_small; the larger positive Catalan lies in (|a|,2|a|], and consecutive registered positive Catalans have ratio at least two. That interval contains at most one Catalan, and then the smaller one is determined.

For one family A=B of J>=c0 L/u rows, define r_s(n) to be the number of rows t in A with n-F_s-C_t an odd prime, n in [X/2,X] of a chosen parity. Count ordered cross-column products. The uniform two-prime upper sieve used in generation 10 bounds each unequal shift pair by O(X w(d)/L^2); shifts >X-3 have no witnesses and can be discarded. Equal shift pairs contribute O(X/L) each by the ordinary prime upper bound. By (2) with k=1, and since J^2/L tends to infinity,
    sum_n sum_{s!=r} r_s(n)r_r(n)
       << X K^2 J^2 Delta/L^2 + X K^2/L
       << X K^2 J^2 Delta/L^2.                                      (3)
This is an upper bound, not a conjectural prime-correlation asymptotic. For a union of B complete central strata, J comparable to B L/sqrt(u), Delta=1, so (3) is O_D(X K^2 B^2/u). Restricting the set of s or the parity only decreases the upper bound.

## 3. Many central valuations with one common Fibonacci index

Let T be the largest index with C_T<=X, m=floor(log_2(T+1)), and fix D>0. Choose any B>=1 complete strata A_w={1<=t<=T: popcount(t+1)=w}, with |w-m/2|<=D sqrt(m). As in generation 15, J_w=|A_w| is comparable to L/sqrt(u), uniformly in these strata, and their union A has J comparable to B L/sqrt(u). The valuation of C_t in A_w is w-1. For large X these Catalans are all even.

For either parity e and integer 4<=K<=u, there are >>_D XK/u targets of parity e in [X/2,X] for which a SINGLE registered Fibonacci index 2<=s<=K supplies >>_D B chosen valuations, each with >>_D sqrt(u) distinct odd primes. The prime summands for different valuations are disjoint automatically at this same s.

Proof: let S be the eligible indices s with F_s of parity 1-e; |S| is comparable to K by the period-three parity pattern, also at K=4. Let r_{s,w}(n) count witnesses with this one s and stratum w. These are distinct primes at fixed n. Uniformly the first moment M_{s,w} is comparable to X J_w/L by PNT: all but O(sqrt(J_w)) selected Catalans are <=X exp(-sqrt(J_w)), since they grow by at least a factor two, and F_s<=2^K=X^{o(1)}. The remaining rows each contribute at most O(X/L). The retained shifts are o(X), so the PNT on their translated dyadic intervals applies uniformly. The second moment is O_D(X J_w^2 u/L^2), from the two-prime sieve, w(d)<<u for nonzero differences, and the diagonal O(X J_w/L), absorbed since J_w u/L tends to infinity.

For a sufficiently large fixed A0, use Q=exp(c u/A0) and let U_s be the targets n in [1,X] such that n-F_s>0 and n-F_s is coprime to the product of odd primes <=Q. Mertens and complete residue blocks give |U_s|<<X/u: the modulus is X^{o(1)}, since c<=1/2. The generation 15 weighted miss estimate, or the band argument of section 1 with Delta=1, gives
    sum_{q<=Q,odd prime} (J_{w,q}/J_w)/q <<_D exp(-A0).
A witness outside U_s has some such q dividing p+C_t. Either p=q, contributing at most J_w Q witnesses, or q misses C_t and p=-C_t mod q. The Brun–Titchmarsh bound used in generation 15 is O(X/(qL)) here, uniformly since Q<=L^c. Thus the mass outside U_s is at most M_{s,w}/4 for fixed sufficiently large A0 and large X.

Choose a small fixed positive c_D and put tau_w=c_D J_w u/L, comparable to sqrt(u). The mass on U_s below tau_w is at most tau_w |U_s|<=M_{s,w}/4. Cauchy–Schwarz using the second moment shows that
    H_{s,w}={n in U_s intersect [X/2,X] of parity e : r_{s,w}(n)>=tau_w}
has size at least a_D X/u, uniformly in s,w.

All the sets H_{s,w} for a fixed s lie in the SAME U_s, of size at most b_D X/u. Sum their indicators over w. Their total mass is at least a_D B X/u, and the pointwise sum is at most B. With delta=a_D/(2b_D), there are at least (a_D/2)X/u targets belonging to at least delta B of these sets. Call this H_s. For each n in H_s the total r_s(n) over all chosen strata is >=tau with tau=c'_D B sqrt(u), for a suitable fixed c'_D>0. Different t produce different primes at this same s. Thus the claimed common-index multiplicity holds on H_s.

By (3), summing ordered intersections of H_s across s in S gives
    sum_{s!=r}|H_s intersect H_r| <<_D X K^2/u^2,
because each intersection contributes at least tau^2 to the cross-column moment. The sum of sizes is comparable to XK/u. Cauchy–Schwarz applied to the sum of their indicators gives
    |union H_s| >>_D (XK/u)^2/(XK/u+XK^2/u^2) >>_D XK/u.
This proves the assertion. In particular, with K comparable to u and all central strata (B comparable to sqrt(u)), a positive fraction of each parity has a common Fibonacci index supporting >>sqrt(u) valuations and >>sqrt(u) primes in each, altogether >>u distinct primes in that one column. Unlike generation 16, no allocation between different Fibonacci indices is needed.

## 4. Dominant and exclusive columns in shorter prefixes

If K=o(u), define epsilon=sqrt(K/u). A target in the above union for which some s with n in H_s has sum_{r!=s}r_r(n)>=epsilon tau contributes at least epsilon tau^2 to (3). There are O_D(XK^2/(epsilon u^2))=o(XK/u) such targets. Consequently on >>_D XK/u targets the common index s has the multiplicity from section 3 and all OTHER columns combined have o(B sqrt(u)) witnesses in the restricted rectangle.

If additionally KJ/L=o(1), the same argument with just one other witness gives an exceptional count O_D(XK^2 J/(L u))=o(XK/u), since tau is comparable to Ju/L. For central strata this condition is KB=o(sqrt(u)). In particular for a single central stratum and K=o(sqrt(u)), there are >>_D XK/u targets with >>_D sqrt(u) witnesses, ALL using the same Fibonacci index within that restricted family. These are not statements about witnesses outside the restriction.

## Verification and limits

The exact finite regression checks the exceptional factor inclusion, factor splitting, uniqueness of equal shifts for fixed different Fibonacci indices, binary valuation, and ordered cross-column moment bookkeeping. It does not verify the analytic inequalities or establish novelty beyond these worker notes. Sources of analytic inputs are the prior generation 10/14/15 notes (classical Mertens, PNT, Brun–Titchmarsh and the uniform two-prime upper sieve); the new argument is the cross-column exponential-tail estimate and its common-index/dominance consequences. No full-target solution, counterexample, upstream filing or Lean check is asserted.
