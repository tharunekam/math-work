# Tunable common core and stronger prefix isolation by a second-moment guard

W39 generation 74, 2026-12-13. Written deduction, not Lean checked and not the full conjecture. Builds on g65 (weighted splitting primes), g67 (uniform exponential moment), g71 (period deletion and equal-shift classes), g73 (common core and separate CRT digits), and the earlier fixed-prefix positive-density proof at 7bb616d87effcf0616e0467b2e0e0d88d749baed. Preserve their authorship. This revisits the analytic inputs rather than treating the structural regressions as proof of a prime-distribution theorem.

## Result

Fix 0 < beta < 1. Write U=log log X, Z=log U. For sufficiently large absolute V0 and sufficiently small positive absolute c,c5, allow ANY parameter

    V0 <= V <= beta Z,     T>=1,     T log(2T) <= c V^2,
    eta = exp(-c5 V^2/T),  Q=exp(exp(V/2)),  B=exp(exp(V)).

For sufficiently large X (uniformly over the indicated V,T), let H_X be all distinct registered shift VALUES h=F_s+C_t<=X/4 with s>=2 and 1<=t<=T; E_h is the complete indexed class of h in that prefix. There is a single odd squarefree core M0, log M0 <= C B, and for each h a residue a_h mod M0, with the conclusions of g73 for the core. Moreover one may adjoin ONE common odd prime R=O(T log X), R>2T(ceil(3 log X)+5), coprime to M0, obtaining M=M0 R. Every tail digit d mod R with d != h mod R is allowed for h. At least

    (1-O(eta)) X/(2 phi(2M) log X)

targets n in [X/2,X], in each resulting CRT class and on n=h+1 mod 2, have the complete registered PREFIX witness class exactly {(n-h,s,t):(s,t) in E_h}. The corresponding core count has phi(2M0) in place of phi(2M). On either parity refinement of each progression the proportion with any prefix representation is O(eta). All h can receive separate tail digits simultaneously; the resulting full CRT classes are pairwise distinct. Constants in these estimates are uniform in h,V,T (the large-X threshold may depend on beta).

The core size is tunable independently of the logarithmic inventory length. The total modulus satisfies log(2M) <= C(B+U+log(2T)), and the exact-class counts for distinct h are disjoint even when core residues coincide. In particular for EACH prescribed t<=T and each parity, at least c1 X/phi(2M0) targets have exactly one indexed prefix witness, in row t, and all singleton classes together give c1 XT/phi(2M0) on each parity. These statements neither exclude witnesses with t>T nor prove full positivity.

Consequences:
* Set V=beta Z. Then T<=c_beta Z^2/log Z is still permitted, with log M0<=C exp(U^beta), a substantial reduction from the g73 bound exp(b U) times a logarithmic factor. The tolerance is now exp(-c5 beta^2 Z^2/T), with NO additional min(A0 Z,...) cap. For T fixed this beats every fixed negative power of U. For large T near the envelope it still tends to zero.
* Set V=log Z-log 4 for large X. Then B=U^(1/4), M0<=exp(C U^(1/4))=(log X)^o(1), M<=(log X)^(1+o(1)), and the prefix can grow up to c' (log Z)^2/log log Z. For each row and parity the singleton target count is at least X/(log X)^o(1). This statement is quantitative, not positive limiting density for growing T.
* Fixed T and fixed sufficiently large V give a bounded core modulus (independent of X in size), recovering positive lower density for each fixed prescribed row, already proved in the earlier fixed-prefix note. The new feature is simultaneous common-core uniformity, explicit size/tolerance tradeoff, and the moving-prefix refinements. The constants are not numerically instantiated; no effective finite frontier for the asymptotic is claimed.

## 1. Re-derive the weighted prime supply

Let alpha=(1+sqrt(5))/2 and K_k=Q(zeta_(2k),alpha^(1/k)) for odd k>=3. Set F=Q(sqrt(5)). Alpha is not a pth power in F for any odd prime p: a positive root v would be an integral unit, norm -1, with 1<v<alpha and integral trace v-1/v strictly between 0 and 1. The degree of the positive pth root over F is p: if a smaller degree d occurred, the product of its d conjugates would be alpha^(d/p) times a pth root of unity, real and hence with root of unity 1; Bezout would put the positive root in F. This real degree-p extension has nonreal conjugates and is nonnormal over F. It cannot lie in the abelian field F(zeta_(2k)). For p|k any pth root in that latter field would give the positive one there, since mu_p is present. Kummer theory (or the subgroup of automorphisms multiplying the radical by roots of unity) therefore gives degree k over F(zeta_(2k)), so

    k phi(k) <= D_k=[K_k:Q] <= 2k phi(k).

K_k is normal over Q: the second conjugate of alpha is -alpha^(-1), and for odd k all roots of x^(2k)-x^k-1 lie in the field. K_k K_l=K_lcm(k,l) by Bezout on the radical exponents and the cyclotomic compositum. The base field F(zeta_(2k)) lies in Q(zeta_(10k)), whose root discriminant is at most 10k; relative discriminant divides the polynomial discriminant k^k times a unit, so root discriminant of K_k <=10 k^2. In particular for indices up to 16H^2, degree O(H^4), log discriminant O(H^4 log(2H)), root discriminant O(H^4).

For each bin of odd k strictly between 2D and 4D there are D indices (D integer). Sum 1/D_k >=1/(32D). For intersections write d=gcd(k,l), a=k/d,b=l/d,m=dab. Since m>4D^2/d and m/phi(m)<=(d/phi(d))(a/phi(a))(b/phi(b)),

    1/D_m <= d^2/(16D^4) (d/phi(d))(a/phi(a))(b/phi(b)).

Using sum_(j<=y) j/phi(j)=O(y), the double sum over the bin is O(1/D); this follows by summing a,b<=4D/d and then d<=4D. The mean estimate follows by expanding j/phi(j) as a sum over its squarefree divisors and the convergent Euler product sum of the averaged divisor weights. No independence of fields is used.

Lagarias--Odlyzko (1.6)--(1.8), page 5 of https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf, rechecked on the page image, give a uniform relative error <=1/10 for the split-prime count on each dyadic interval (x,2x] once log x>=A(2H)^16 for an absolute large A. Indeed the exceptional gap is at least a constant over max(log discriminant, root discriminant) in these normal fields, and the ordinary error is O(x exp(-c sqrt(log x/D_k))); both are negligible relative to x/(D_k log x) under the displayed cutoff, also for all composita. This uses the effective unconditional normal-field exceptional-zero bound, not GRH or independence.

Take L=floor(V/200), H=2^L T, and use bins D=2^j T, 0<=j<=L. For q splitting in one or more of these fields let J(q) be the largest such index. The first and second moments in one bin give at least c x/(D log x) primes splitting in that bin, by Cauchy--Schwarz on the number of fields in which each q splits. Pointwise J(q)>=sum_(qualifying bins) 2^j T. A split prime has the two Fibonacci eigenvalues as kth powers modulo q, so its full Fibonacci-pair period P(q) divides (q-1)/J(q), and 2T<J(q)<4H. Summing over bins and then full dyadic intervals between Q and B gives

    sum J(q)/q >= c0 V^2

for all sufficiently large V: log log Q=V/2, log log B=V, L is proportional to V, and the cutoff log Q=exp(V/2)>=A(2H)^16 holds since T=O(V^2) and 16 log(2)/200<1/2. Delete P(q)<=sqrt(q)/log q as in g71: on (x,2x] each such q divides some F_j with j<=sqrt(2x)/log x; their number is O(x/(log x)^3) by the logarithm of the product of these Fibonacci numbers. Total deleted weight is O(H/(log Q)^2), negligible for V large.

## 2. Global exceptional conductor and one tail prime

The indexed inventory size is <=T Y, Y=ceil(3 log X)+5, and every actual prefix witness for n<=X is in it (F_s grows exponentially). Use two distinct ordinary primes in (2TY,4TY] and (4TY,8TY], by Bertrand's postulate; both exceed B for large X since V<=beta Z with beta<1. Form the product of all core primes and both candidates. Exclude one odd prime factor of the possible X-exceptional conductor if it divides twice this product, as in g73; if it is a core prime the cost is <=4H/Q, otherwise the other tail prime remains. Take M0 to be the product of all retained core primes and R one retained tail candidate. Every divisor of 2M0R avoids the exceptional conductor. The ordinary prime-counting estimate (with exponential error) now holds uniformly at the relevant shifted endpoints in [X/4-1,X]: an x-exceptional character not X-exceptional has beta_zero<=1-b_Page/(2 sqrt(log X)), so its term is itself exponentially small. Rechecked Drappeau--Fiorilli, Theorem 1.2 and (1.4), pages 2--3 at https://drappeau.perso.math.cnrs.fr/documents/moment1-sw.pdf (DOI 10.1112/tlm3.12030). We use only small moduli, log(2M0R)<=C(B+U+log(2T))=o(sqrt(log X)); Chebyshev's theta bound gives log M0<=C B.

## 3. The new guard: use the uniform second moment, not the pointwise bound O(U)

For a given h remove the WHOLE class E_h from the indexed inventory and put w_h(z)=product_(odd p|h-z)(p-1)/(p-2) on every remaining indexed shift. Uniformly, in each row,

    sum_s w_h(F_s+C_t)^2 <= C Y.

For completeness this follows by the same elementary telescoping as g67: at a dividing prime q the increment of the squared partial product is O((log(2q))^2/q), by the Mertens bound on the complete partial product. The number of indices where q divides the difference is <=4(Y/P(q)+1): Cassini gives at most four consecutive pair states with specified first coordinate, and the states in a period are distinct. The nonzero differences have log(2+|h-z|)=O(Y). Truncate at Y^2, losing o(1) uniformly in the squared weight by the divisor-log budget and Mertens. The 1/Y error from counting incomplete periods is O((log(2Y))^3/Y), by the reciprocal sum over integers. The infinite sum of (log(2q))^2/(qP(q)) converges: split dyadic blocks into P(q)<=q^(1/3) (at most O(x^(2/3)/log x) primes by the Fibonacci product budget), and the rest (gain x^(-1/3)). This proves the uniform second moment with an absolute constant. In particular the total initial weight divided by Y is O(T).

At a current core residue a mod m set

    A=(m/phi(m))/Y * sum_(surviving gcd(a-z,m)=1) w_h(z).

Assume A>=eta. For a new q, the unrestricted protected mass (shifts z congruent to h mod q) on EACH row is, by Cauchy--Schwarz and the period count, <= C Y sqrt(1/P(q)+1/Y). The surviving protected mass is no larger. Thus its normalized fraction of the currently surviving weight is at most

    C eta^(-1) T log q sqrt(1/P(q)+1/Y).

Here m/phi(m)<=C log q by ascending prime selection and Mertens. This bound is independent of U except for the vanishing incomplete-period term. Using P(q)>sqrt(q)/log q, q>=Q, log q<=exp(V), eta^(-1)=exp(c5 V^2/T), T=O(V^2), it is bounded by

    exp(O(V^2)) [exp(-exp(V/2)/4) + Y^(-1/2)].

The first term is as small as desired for large V, and the second tends uniformly to zero for V<=beta Z. Thus the normalized protected mass is <=1/4 throughout, without any pointwise O(U) loss. This is the reason V can be chosen independently of Z and eta need not be capped by a negative power of U.

The inventory occupies at most T(q-1)/J(q) residues. A nonprotected residue b therefore carries >=3J(q)/(4T(q-1)) of the normalized surviving weight. Choose it by CRT. The exact recurrence gives

    A_new/A = q/(q-1)*(1-mu(b)) <= 1-J(q)/(4T(q-1))
              <= exp(-J(q)/(4Tq)).

Process ALL retained core primes, so M0 is common to every h. When A<eta choose any residue !=h mod q; then A_new<=A q/(q-1)<eta Q/(Q-1). After the first crossing this bound remains invariant (if above eta use the guarded contraction). A crossing must occur, since otherwise A_final<=CT exp(-sum J(q)/(4Tq))<eta by T log(2T)<=c V^2 and log(1/eta)=c5 V^2/T, choosing c,c5 small. This proves A<=eta Q/(Q-1) on the common core for all h.

## 4. Exact count, tail allocation and row summation

Any d!=h mod R preserves the unit protected residual and raises normalized survivor weight by at most R/(R-1)<2. There are R-1>TY>=|H_X| allowed digits for each h. Greedily select distinct allowed digits, irrespective of any overlap of core residues. The full CRT residues are then pairwise different. All allowed tail refinements, not only the selected ones, are covered by the estimate.

For m=M0 or M0R, refine by n=h+1 mod 2. The protected prime translates number (1+O(1/log X)) X/(2 phi(2m) log X) by the endpoint PNT, since h<=X/4. For a surviving unit competitor with difference h-z nonzero, the two-linear-form upper sieve gives at most

    C N/(log N)^2 (2m/phi(2m))^2 w_h(z) + O(N^(1/16)),
    N=X/(4m)+O(1).

Rechecked Montgomery--Vaughan, Corollary 1, (1.7)--(1.8), p.120, https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf. To see uniformity, choose sieve level D=floor(sqrt N), y=D^(1/8). For each prime q<=y take nu(q)=0 if q divides 2m, 1 if q divides h-z but not 2m, 2 otherwise. Restrict the squarefree denominator sum to these primes. In its normalized Euler-product weights the probability of selecting q is nu(q)/q, so expected log divisor <=2 log y+O(1); Markov leaves a fixed positive fraction with divisor<=D. Comparison of the local factors with (1-1/q)^2 gives the squared totient factor and w_h(z); the small prime values at most y contribute at most 2y possibilities since both forms are injective. Corollary 1 has denominator terms (N+3dz/2)^(-1), bounded below by a constant times 1/N for d,z<=sqrt N. This is an upper sieve only.

Summing competitors, then dividing by the protected count, gives O(A)=O(eta); parity costs only the factor two in m/phi(m). Nonunit residuals can be prime only if equal to a prime divisor of 2m, at most TY omega(2m) exceptions. The summed errors and prime-power corrections are o(eta) uniformly, since log m=o(sqrt(log X)), Y=O(log X), T=O(Z^2), eta>=exp(-O(Z^2)). The count of ANY prefix representation on either parity refinement is O(eta) by Brun--Titchmarsh on each unit shift over the positive portion of its interval (or the larger interval of length X/2+O(1)), plus the negligible nonunit exceptions and one protected shift, whose fraction is O((2m/phi(2m))/log X)=o(eta) (Mertens gives O(log max(B,R))=O(U)). This establishes both conclusions without a lower sieve for prime pairs.

For a fixed h the core count can also be recovered by summing all R-1 reduced tail digits, since phi(2M)=phi(2M0)(R-1). Distinct classes give disjoint exact-class target sets by definition. For each t<=T take 4T+4<=s<=floor(log X/(2 log 2)); both adjacent Fibonacci gaps exceed C_T<4^T, so these h are singleton classes even against all earlier and later Fibonacci indices. F_s<=2^s<=sqrt X and C_T=X^o(1), hence h<=X/4; the period-three Fibonacci parity pattern gives >=c log X classes of either parity on each row. Summing their core exact-class counts proves the per-row and total singleton bounds (enlarge V0 so O(eta)<1/2 uniformly under the parameter condition).

## 5. Verification limits

The finite regression separately checks the actual prime and pair periods of nine split-period examples, the scaled rational truncated weights, Cassini occurrence counts, row and aggregate Cauchy inequalities, the sufficient squared guard and exact contraction where it passes, and distinct single-prime tail allocations. Failed finite guards are skipped, not claimed as asymptotic failures. The regression does not test the Chebotarev supply, the PNT, the upper sieve, or full positivity. The analytic derivations above revisit the main inherited inputs and cited source formulas, but separate reviewer sign-off and Lean formalization remain outstanding. No counterexample and no universal solution is established; no upstream filing is warranted.
