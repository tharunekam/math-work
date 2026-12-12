# Exponential moments of Fibonacci-shift singular weights

W39 generation 67, 2026-12-12 UTC. This is a new written strengthening of the [generation 65 maximum-envelope theorem](../generation65-maximum-envelope/README.md), not a proof of the complete registered A154404 conjecture. The registered indices remain s >= 2, t >= 1, and the prime is odd. Independent external analytical review and Lean verification remain outstanding. The proof below reuses the weighted splitting-prime supply of g62/g65 and exceptional-conductor argument of g63; it does not claim external novelty beyond the documented branch literature.

## Result

Put U=log log X and Z=log U, and define D_r=min(U,1+log r). For arbitrary fixed delta>0, integer A0>0, and 0<alpha<1, the conclusions of g65 hold with the following stronger sufficient second regime, for sufficiently large X:

    T log(2 T D_r) <= c_alpha Z^2,     1 <= r <= exp(U^alpha),
    eta = exp(-min(A0 Z,c5 Z^2/T)).

Here c_alpha,c5>0 are sufficiently small constants depending on the fixed parameters, and the arbitrary r distinct protected pairs satisfy s_i>=4T+4, 1<=t_i<=T, F_(s_i)<=X^(1/4), just as in g65. There exists a common odd squarefree M with log(2M)<=min((log X)^delta,(log X)^(1/8)) and residue a modulo M. Each h_i=F_(s_i)+C_(t_i) is the unique indexed shift of a representation within the first T Catalan rows for at least

    (1-O(eta)) X/(2 phi(2M) log X)

targets in [X/2,X] of the common progression (on its appropriate parity refinement), and on either parity refinement only an O(eta) fraction of all progression members have ANY representation within those rows. The sets of prefix-unique targets for distinct protected pairs are disjoint.

In the first regime of g65 one may additionally replace the family-size bound Q^(1/12) by Q^(1/3), where Q=exp(b exp(-KT) U), b=min(delta/4,1/16), T<=cZ and K,c are suitably chosen as before; the error there remains O(U^(-A0)). Thus the first regime permits r <= (log X)^(b exp(-KT)/3).

For example, for any fixed D>0 and r<=exp(Z^D), the new second regime permits T up to c_D Z^2/log Z; it is not limited to O(Z) when r is a positive power of U. This is because the logarithm of the initial envelope is now O(log Z) instead of potentially O(Z). The asserted errors tend to zero. None of these prefix-free targets is certified to lack witnesses in later Catalan rows.

## 1. New elementary exponential moment lemma

Let Y>=3 and consider arbitrary integer u with log(2+|u-F_s|)<=C0 Y for all s in a subset E of 2<=s<=Y for which u-F_s != 0. Define

    w(d)=prod_(odd prime q|d) (q-1)/(q-2).

There exist lambda>0 and C1 depending only on C0 such that

    (1/Y) sum_(s in E) exp(lambda w(u-F_s)) <= C1.       (1)

This is uniform in u and E, including varying u with Y. No probability or independence assumption about divisors is made. For the application u=h_i-C_t and E is the unprotected row, with C0 absolute by Binet's bound and the g65 inventory.

Let P(q) be the period of the Fibonacci pair modulo the odd prime q. The pair map is invertible, so all states in a period are distinct. Cassini gives b^2-ab-a^2=+1 or -1 for every consecutive pair (a,b); for each fixed a each equation has at most two roots b. Thus the number of s in E for which q|u-F_s is <=4(Y/P(q)+1). This remains true when the zero differences have been removed.

For any y>=3, Mertens' product bound gives

    prod_(3<=p<=y prime) (p-1)/(p-2) <= C2 log(2y).

Indeed the quotient of each factor by p/(p-1) is 1+1/(p(p-2)), and the infinite product of the quotients converges. Write w_q for the partial product of factors dividing a fixed nonzero d at primes <=q. At a dividing prime q the preceding partial product w_- satisfies w_q-w_-=w_q/(q-1). By the mean-value theorem,

    exp(lambda w_q)-exp(lambda w_-)
        <= lambda w_q exp(lambda w_q)/(q-1)
        <= C3 log(2q) q^epsilon / q,                    (2)

where we fix epsilon=1/12 and choose lambda>0 small enough that lambda C2<=epsilon. At a prime not dividing d the increment is zero. The implied constant is absolute for fixed lambda.

For q>Y^2 the divisor-log budget sum_(q|d) log q <= C0 Y implies

    sum_(q|d,q>Y^2) 1/(q-2) = O_C0(1/(Y log Y)).

Moreover the partial product up to Y^2 is O(log Y), so the full w(d) differs from that partial product by O_C0(1/Y). Consequently the exponential of the full weight is at most a bounded constant times the exponential of the truncated weight. This handles arbitrarily large prime factors without a period error proportional to their number.

Telescoping (2) over q<=Y^2 and summing over E bounds the normalized truncated moment by a constant times

    1 + sum_(q<=Y^2 odd prime) log(2q) q^(-1+epsilon)/P(q)
      + (1/Y) sum_(q<=Y^2 odd prime) log(2q) q^(-1+epsilon).

The final sum is O(Y^(2epsilon-1) log(2Y)) by comparison with all positive integers. The infinite extension of the period sum converges: on x<q<=2x, the primes with P(q)<=q^(1/3) divide the product of F_j for 1<=j<=floor((2x)^(1/3)). That product has logarithm O(x^(2/3)), hence there are O(x^(2/3)/log x) such primes. Even dropping 1/P(q), their block contribution is O(x^(-1/3+epsilon)). The remaining primes have P(q)>x^(1/3), and even counting all integers their block contribution is O(log(2x) x^(-1/3+epsilon)). Summing dyadically is convergent since epsilon<1/3. This proves (1). Small Y may be covered by increasing C1. All estimates are independent of the position of the residue u mod q.

## 2. New logarithmic maximum envelope

Use the g65 indexed inventory I=(s,t), 2<=s<=Y=ceil(3 log X)+5, 1<=t<=T, with the protected pairs removed. Each protected shift is unique in the prefix: the adjacent Fibonacci gaps exceed C_T, so no other pair has that value. Therefore the weights w_i(z)=w(h_i-z) are defined for every indexed z in I. Retain multiplicities of coincident unprotected shifts. Set W(z)=max_i w_i(z).

On one row, normalize by Y and extend the sequence to Y entries by filling the omitted entries with the value 0. By (1), each i has sum exp(lambda w_i) <= C1 Y on the actual inventory of the row. At each actual entry exp(lambda W)<=sum_i exp(lambda w_i). The padded entries contribute at most Y. Jensen's inequality gives

    exp((lambda/Y) sum_(z in row) W(z)) <= 1+C1 r,

hence sum W/Y <= (1/lambda) log(1+C1 r). Independently, the same divisor-log budget and Mertens bound give W(z)=O(log Y)=O(U), as in g65. Summing over all rows yields

    (1/Y) sum_(z in I) W(z) <= C4 T min(U,1+log r) = C4 T D_r.   (3)

This replaces the prior O(T min(U,r)). It is essential that the exponential moment is uniform; merely having bounded fixed moments with unspecified constants would not justify a logarithmic maximum.

## 3. Stronger period filter and protected mass

In the weighted splitting-prime supply of g65 sections 1-2, strengthen the retained period requirement to P(q)>q^(5/12). On a dyadic block (x,2x] the rejected primes divide the product of F_j up to floor((2x)^(5/12)), whose logarithm is O(x^(5/6)). There are O(x^(5/6)/log x) rejected primes. Since J(q)<4H, their total J(q)/q loss over q>=Q is O(H Q^(-1/6)/log Q). It is o(1) in both parameter regimes.

Keep all other weighted-supply hypotheses of g65, with L=floor(Z/200), H=2^L T, Q above exp(A(2H)^16) and B=exp(bU). For the chosen odd splitting index J(q)>2T, P(q)|(q-1)/J(q), so the prefix inventory occupies at most T(q-1)/J(q) residue classes. Before selection, exclude a prime factor from every relevant exceptional conductor for the 2r prime-counting endpoints as in g65. The deletion costs O(rH/Q), still o(1) if r<=Q^(1/3). No exceptional zero is computed or assumed absent.

For each selection stage set

    A_M = (M/phi(M))/Y * sum_(z in I, gcd(a-z,M)=1) W(z).

As long as A_M>=eta, the normalized surviving mass on the protected residues is at most

    O(eta^(-1) U T r log q (q^(-5/12)+1/Y)).

This follows from the at-most-four states bound used in (1), the uniform pointwise weight bound O(U), and M/phi(M)=O(log q) for ascending prime selection. Now r<=Q^(1/3) and q>=Q imply r q^(-5/12)<=Q^(-1/12); also r<=B^(1/3), so r/Y<=exp(-(1-b/3)U) up to an absolute constant. With eta>=U^(-A0), log q<=bU, T=O(Z^2), and log Q>=U^gamma for fixed gamma>0, both terms tend to zero uniformly. For large X the protected mass is at most 1/4.

Choose a nonprotected residue carrying at least 3J(q)/(4T(q-1)) of the mass, and extend the CRT. As in g65 the exact update gives

    A_(Mq) <= A_M exp(-J(q)/(4Tq)).

By (3) it is sufficient to supply 4T log(C4 T D_r/eta)+O(T) of weighted primes. Neither the contraction nor the maximum depends on any independence between Fibonacci or Catalan residues.

## 4. Parameter comparison and analytic conclusions

For the second regime set beta=(1+alpha)/2, Q=exp(U^beta), B=exp(bU). The g65 Chebotarev cutoff holds since 16 log(2H)+O(1) <= (16 log(2)/200+o(1)) Z < beta Z. Since r<=exp(U^alpha), eventually r<=Q^(1/3). The total available weight after the two deletion operations is >=c2(1-beta)Z^2. The proposed new condition and adaptive eta make the required weight at most

    O(T log(2T D_r))+4 min(A0 T Z,c5 Z^2).

Choose c_alpha,c5 sufficiently small to ensure this is below the available weight. This reaches A_M<eta. The choice log(2M)<=log 2+B log B<=min((log X)^delta,(log X)^(1/8)) is unchanged.

For the first regime, Q=exp(b exp(-KT)U) and T<=cZ with Kc<=1/4. The dyadic weighted supply is >=c3 K T Z (after harmless endpoint loss); the required weight with eta=U^(-A0) is O_A0(TZ), since D_r<=U. Take K sufficiently large and then c sufficiently small, exactly as in g65. All deletions and the stronger mass guard remain negligible for r<=Q^(1/3). The modulus bound is unchanged.

The endpoint PNT and upper-sieve argument from g65 section 5 now applies unchanged to A_M<eta and the relaxed family size. More explicitly: the two exceptional terms vanish by conductor avoidance, prime powers and the uniform error are negligible since log(2M)<=(log X)^(1/8), and every protected residual is of size comparable to X. Thus its prime translates number (1+O(1/log X)) X/(2 phi(2M) log X). A competitor with nonunit residual contributes only if that residual equals a divisor prime of 2M; at most TY omega(2M) possibilities are negligible. A unit competitor contributes at most C N/(log N)^2 (2M/phi(2M))^2 w_i(z)+O(N^(1/16)) by the two-residue upper sieve, where N=X/(4M)+O(1) is the number of integers in a parity refinement of [X/2,X]. (The occurrence of X/(2M)+O(1) for the refined interval in g65 section 4 is a harmless factor-two typo; section 5 uses the correct X/(2M') with M'=2M.)

After summing, the unprotected competitors' main terms divided by the protected prime count are O(A_M)=O(eta); all inventory and sieve errors are negligible. The other protected shifts contribute O(r U log B/log X)=o(U^(-A0)), also with r<=B^(1/3). This establishes the prefix uniqueness count, not a lower bound on prime pairs. Brun--Titchmarsh and W>=1 give the prefix-represented fraction O(A_M)+O(r log B/log X)=O(eta) on each parity refinement separately; the same nonunit exceptions are negligible. Both inherited conclusions therefore hold under the stronger assumptions.

## 5. Source checks and limitations

The page images of Lagarias--Odlyzko, *Effective Versions of the Chebotarev Density Theorem*, p.5, (1.6)-(1.8) (https://aareyanmanzoor.github.io/assets/articles/lagarias-odlyzko.pdf#page=5), and Montgomery--Vaughan, *The large sieve*, Corollary 1, p.120 (https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf#page=2), were rechecked in this recovery. Drappeau--Fiorilli, DOI 10.1112/tlm3.12030, Theorem 1.2 and (1.4) (https://londmathsoc.onlinelibrary.wiley.com/doi/full/10.1112/tlm3.12030) were rechecked in HTML. The prior normal-field degree/compositum, discriminant and weighted dyadic supply bounds of g65 are inherited, not newly formalized here.

Run python3 regression.py for exact finite structural checks of telescoping and Jensen using positive truncated exponential polynomials, with truncated primes <=127. The checks include Cassini, the four-state bound, the increment bound, row sums and indexed maximum aggregation. The polynomial and the truncated products are regression devices, NOT a verification of the exponential asymptotic, its constants, Chebotarev or prime distribution. The written proof above is the argument for the new asymptotic. The full target remains unresolved; no upstream filing is justified.
