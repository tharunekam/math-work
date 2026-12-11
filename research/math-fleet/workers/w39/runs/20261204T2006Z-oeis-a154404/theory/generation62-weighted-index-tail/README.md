# Weighted dyadic splitting-index union: stronger moving-prefix uniqueness

Continuation of generation 62's odd-index-union argument at 9aacd4c2a503a5d3308e454f8d26bbc32fcf07a3, itself extending generation 61 and the fixed-prefix argument at 7bb616d87effcf0616e0467b2e0e0d88d749baed. Same registered indices s>=2, t>=1, odd prime. This is a written analytical argument, not independent analytical review or Lean certification. The full conjecture is unresolved.

## Statement

Let L_i(X) denote the i-fold iterated natural logarithm. There is an absolute c>0 such that, for every fixed epsilon>0, sufficiently large X, every integer 1<=T<=c L_4(X)^2/L_5(X), every prescribed m in [1,T] and either parity, at least c_epsilon X/(log X)^(1+epsilon) integers in [X/2,X] of that parity have exactly one registered indexed representation with t<=T, at t=m. The protected Fibonacci index may depend on T and parity. No restriction or assertion is made about representations with t>T. In particular the least required Catalan index among represented integers in dyadic intervals grows at least at this rate, by choosing m=T.

## Weighted local supply

Use the exact Kummer fields K_k=Q(zeta_(2k),alpha^(1/k)) for odd k>=3, alpha=(1+sqrt(5))/2, from the preceding packet. In particular k phi(k)<=D_k=[K_k:Q]<=2k phi(k), K_k K_l=K_lcm(k,l), root discriminant <=10k^2. Its proved gcd sum is sum_{k,l in I_R}1/D_lcm(k,l)=O(1/R), where I_R is the R odd integers strictly between 2R and 4R. Also sum_{k in I_R}1/D_k >= c/R.

Set L=ceil(sqrt(T log(2T))), H=2^L T, R_j=2^j T (0<=j<=L). For a rational prime q let J(q) be the largest k in these bins for which q splits completely in K_k, or zero if none. Pointwise

    J(q) >= sum_j R_j 1_{q splits in some K_k with k in I_Rj}.

Indeed the sum is at most twice its largest contributing R_j, strictly below any qualified k in that bin. This is crucial: no independence of splitting events at different scales is assumed and a prime is used only once.

By the uniform effective Chebotarev calculation of the preceding packet, increasing its absolute A if necessary, the relative error in counting split primes is <=1/10 for x>=Q_H=exp(A(2H)^16) and every odd m<=16H^2. Subtract the counts at x and 2x (or enlarge A to absorb the elementary Li ratio); the count in (x,2x] is between positive absolute constants times x/(D_m log x). For each R_j separately apply Cauchy-Schwarz to the sum of the splitting indicators over primes in (x,2x]. The first moment is >=c x/(R_j log x), the second <=C x/(R_j log x) by the compositum and gcd sum, giving at least c' x/(R_j log x) distinct primes in the union. Therefore

    sum_{x<q<=2x} J(q)/q >= c'' (L+1)/log x.

Sum full dyadic blocks between Q_H and B_T=exp(exp(B0 L)). The weighted mass is >= c''' (L+1)(log log B_T-log log Q_H-O(1)). Here log log Q_H=O(L), uniformly T>=1. Taking B0 sufficiently large gives any prescribed constant multiple of T log(2T), since L^2>=T log(2T).

Discard q with Fibonacci pair period P(q)<=(log q)^6. In a block (z,2z], such a prime divides some F_s for s<=floor((log(2z))^6); the log of the product of these positive Fibonacci numbers is O((log z)^12). Thus the number of such primes is O((log z)^11). The total discarded weighted mass above Q_H is O(H(log Q_H)^11/Q_H), negligible (increase A to make it <=1). The splitting tests imply P(q)|(q-1)/J(q), since both roots alpha and beta of x^2-x-1 are J(q)-th powers and q is 1 modulo 2J(q); q>Q_H excludes ramification. The translated Fibonacci support for the first T Catalan rows has at most T(q-1)/J(q) residues.

## Stronger contraction

Retain generation 61's protected shift h=F_s+C_m with F_s above the Catalan-prefix gap and parity chosen so h+1 has the required parity. The nonprotected shift differences are nonzero. Use exactly its finite inventory, singular-ratio weights, M, R, and normalized survivor weight A_M. Its uniform second-moment and Mertens bounds imply, while A_M>=eta, that the normalized mass at h mod q is at most C T eta^(-1)((log q)^(-2)+log q/sqrt(Y)), where Y is of order log X. Here the first term is uniformly small by q>Q_H and the second tends to zero under the bound on T below; take their sum <=1/4.

Hence some residue b other than h has mass mu at least 3J(q)/(4T(q-1)). Select that residue for R modulo q. The exact CRT and Euler-factor update gives

    A_(Mq)/A_M = q(1-mu)/(q-1)
                <= 1-J(q)/(4T(q-1))
                <= exp(-J(q)/(4Tq)),

since J(q)>=2T. This strengthens the half-support contraction by keeping the actual qualified index. All selected primes are distinct, and gcd(R-h,M)=1 is maintained. Starting from A_2=O(T), the weighted mass proved above is enough to drive A_M below any fixed eta>0 by choosing B0 large (depending on eta). Stop at the first such stage.

## Scale choice and prime counts

For T<=c L_4(X)^2/L_5(X), choosing c sufficiently small ensures B0 L<=L_4(X)/4 for sufficiently large X. Consequently log B_T<=L_3(X)^(1/4), T log B_T/sqrt(Y)=o(1), and log M<=O(B_T log B_T)=o(L_2(X)); in particular M<=(log X)^delta for every fixed delta>0 eventually. Apply the unchanged protected progression Siegel-Walfisz and two-linear-form upper sieve argument of generation 61 (uniformly over the same finite shift inventory). The upper-bound union estimate is O(A_M) times the protected prime count, so a sufficiently small fixed eta leaves a positive constant fraction. The protected count is asymptotic to X/(2 phi(M) log X) for the shifted interval, hence at least c_epsilon X/(log X)^(1+epsilon). The finite inventory contains all possible prefix representations on the interval. This proves the stated prefix property. The ineffective threshold and analytical dependencies are inherited from generation 61 and the preceding generation 62 packet. This is not a proof of positivity for all n or a counterexample.

## Exact regression

verify.mjs compares splitting roots against independently computed Fibonacci periods (fast doubling with divisor reduction), and Catalan recurrence against binomial evaluation. It checks the weighted dyadic inequality and support size, and performs exact weighted CRT contractions with a protected shift. Every selected prime in these 110 finite scenarios has J>2T. Repeated gcd filtering checks the survivor inventory after each contraction. The regression tests finite identities only, not Chebotarev, Siegel-Walfisz, the two-form upper sieve, or the complete analytical theorem. Run node verify.mjs; the recorded result is result.json.
