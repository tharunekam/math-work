# Exceptional-conductor avoidance: a third-iterated-log moving prefix

Generation 63; full registered Hou–Zeng conjecture (s >= 2, t >= 1, odd prime) remains open. This is a written unconditional deduction, not a Lean proof or an independently reviewed analytic result.

## Statement

Write L_j(X) for the j-fold iterated natural logarithm. There exists an absolute c>0 such that for every fixed delta>0, sufficiently large X, every integer

    1 <= T <= c L_3(X)^2 / L_4(X),

every m in [1,T], and either parity, at least

    c_1 X exp(-(log X)^delta) / log X

integers n in [X/2,X] of the specified parity have exactly one registered representation with Catalan index t <= T, and that representation has t=m. Here c_1>0 is an absolute constant, with the sufficiently-large threshold allowed to depend on delta. No assertion about representations at t>T is made. Choosing m=T shows that the maximum, over represented n in each sufficiently large dyadic interval, of their least Catalan index is at least floor(c L_3(X)^2/L_4(X)). This improves the preceding L_4^2/L_5 index scale, with a weaker counting bound (still X^(1-o(1))). It does not establish the universal conjecture.

## Inputs and lineage

Use the exact Kummer-degree/compositum and weighted splitting-index estimates in [generation 62, odd-index union](https://github.com/tharunekam/math-work/blob/9aacd4c2a503a5d3308e454f8d26bbc32fcf07a3/research/math-fleet/workers/w39/runs/20261204T2006Z-oeis-a154404/theory/generation62-odd-index-union/README.md) and [generation 62, weighted index tail](https://github.com/tharunekam/math-work/blob/fef8aca00a0ab16f4b160afbc6fa0b9628482e15/research/math-fleet/workers/w39/runs/20261204T2006Z-oeis-a154404/theory/generation62-weighted-index-tail/README.md), with the uniform protected-shift singular-weight argument of generation 61. These are written deductions, not independently analytically certified. Preserve the earlier fixed-prefix result at 7bb616d87effcf0616e0467b2e0e0d88d749baed. The only analytic change here is the prime-in-progression lower bound and the resulting enlarged CRT modulus budget.

Let L=ceil(sqrt(T log(2T))), H=2^L T, Q_H=exp(A(2H)^16), B_T=exp(exp(B_0 L)), with absolute constants A,B_0 chosen as in the preceding argument (increase B_0 after fixing A). For q in (Q_H,B_T] retain its largest qualified odd Kummer index J(q) from the dyadic bins (2R,4R), R=2^j T, 0<=j<=L. After excluding small Fibonacci periods P(q)<=(log q)^6, the weighted supply sum J(q)/q exceeds any prescribed absolute multiple of T log(2T) on taking B_0 sufficiently large. Indeed the first/second splitting moments, exact compositum identity and sum over dyadic bins give a lower bound proportional to L(log log B_T-log log Q_H); the small-period deletions cost O(H(log Q_H)^11/Q_H). Each qualified q satisfies 2T<J(q)<4H and P(q)|(q-1)/J(q). No independence between scales is used.

## 1. Remove exceptional conductors before any CRT choice

For prescribed T,m,parity fix the protected shift h=F_s+C_m with s in {4T+4,4T+5,4T+6} and h+1 of that parity. The adjacent Fibonacci gaps exceed C_T, so h is unique in the prefix inventory. In particular h<=exp(O(T)). Put x_1=floor(X)-h, x_0=ceil(X/2)-1-h. These positive endpoints are fixed before choosing any CRT primes.

Use Page's theorem and the classical uniform prime-number theorem with exceptional term. For each x=x_i, put Q=T_height=exp(sqrt(log x)). There is at most one x-exceptional primitive real Dirichlet character, of conductor d_i. Uniformly for a reduced residue class a modulo M with M<=exp((log x)^(1/4)), the formula is

    psi(x;M,a) = x/phi(M)
        - 1_{d_i | M} chi_i(a) x^beta_i/(beta_i phi(M))
        + O(x exp(-c_0 sqrt(log x))),

where the middle term is absent if no exceptional character exists. Reference: Sary Drappeau and Daniel Fiorilli, *The first moment of primes in arithmetic progressions: beyond the Siegel–Walfisz range*, Trans. London Math. Soc. 8 (2021), 174–185, Theorem 1.2 and (1.4), https://doi.org/10.1112/tlm3.12030; their reference [11], Corollary 11.17. This is the classical individual-modulus formula, not an application of a first-moment result. Its error is absolute and uniform in the stated smaller range.

Let P_all be the product of 2 and ALL qualified candidate primes q retained above. For each existing d_i:
* If d_i does not divide P_all, do nothing.
* Otherwise d_i is squarefree. A nonprincipal primitive exceptional character cannot have conductor 1 or 2. Thus d_i contains an odd prime divisor q_i from the candidate list. Delete ONE such q_i.

For every subproduct M of the remaining list times 2, d_i does not divide M. This remains true for both endpoints, even if the exceptional characters differ. No search for, estimate of, or assumption on the size of 1-beta_i is needed. These deletions cost at most 8H/Q_H of weighted supply, since at most two primes were deleted, each with J(q)<4H and q>Q_H. Increasing the supply target by 1 absorbs this loss. The choice is existential, not an algorithm to identify actual exceptional zeros.

## 2. Repeat the normalized weighted CRT contraction

Take Y=ceil(3 log X)+5 and the same finite (s',t) inventory, s'=2..Y, t=1..T, omitting the protected pair. All possible prefix representations at n<=X occur in this inventory. Write z=F_s'+C_t and w(z)=product over odd primes p dividing h-z of (p-1)/(p-2), counting indexed shifts separately. The generation-61 uniform second-moment estimate per row and generation-62 argument give, for M a selected subproduct times 2 and residue R protecting h,

    A_M = (M/phi(M))/Y * sum_{gcd(R-z,M)=1} w(z).

Initially A_2=O(T). While A_M>=eta, for an absolute small fixed eta, the normalized surviving weight at residue h mod q is bounded by

    C T eta^(-1) [(log q)^(-2) + log(q)/sqrt(Y)].

This follows from the four-state bound at a specified Fibonacci residue, the row second moment, Cauchy-Schwarz, P(q)>(log q)^6 and Mertens. We check the required scale below. Once this mass is at most 1/4, the support bound T(q-1)/J(q) gives some b != h mod q carrying mass at least 3J(q)/(4T(q-1)). Adjoin q by choosing R'=b mod q and R'=R mod M. Then gcd(R'-h,Mq)=1, and the exact normalized update gives

    A_(Mq) / A_M <= exp(-J(q)/(4Tq)).

Process each remaining prime at most once, stopping as soon as A_M<eta. Since the weighted supply still exceeds a sufficiently large absolute multiple of T log(2T), this stopping condition is reached. This construction never introduces either exceptional conductor. No coprimality is claimed for the competing shifts that have been eliminated.

## 3. Third-log scale and prime count

Choose absolute c sufficiently small that B_0 ceil(sqrt(T log(2T))) <= L_3(X)/4 throughout 1<=T<=c L_3(X)^2/L_4(X) for sufficiently large X. The bounds follow directly:

    log B_T <= (L_2(X))^(1/4),
    B_T <= exp((L_2(X))^(1/4)),
    log M <= log 2 + B_T log B_T = exp(o(L_2(X))).

Thus for every fixed delta>0, log M <= (log X)^delta eventually, uniformly in the allowed T. In particular M<=exp((log X)^(1/5)) and hence M<=exp((log x_i)^(1/4)) at both endpoints (x_i asymptotic to a positive multiple of X). Also h=X^{o(1)}, T=(log X)^{o(1)}, and T log B_T /sqrt(Y)=o(1). The first term of the protected mass bound is uniformly small by q>Q_H, increasing A if necessary; the second is o(1). These verifications justify the contraction used above without circular dependence on M.

Take a=R-h mod M. By gcd(R-h,M)=1 and conductor avoidance, subtract the two individual-modulus PNT formulas. The error O(X exp(-c_0 sqrt(log X))) is o(X/phi(M)), since phi(M)<=M<=exp((log X)^(1/5)). Prime powers of exponent >=2 contribute at most O(sqrt(X) log^2 X), also negligible relative to X/phi(M). All remaining primes are odd because M is even and a is odd. Hence at least c_2 X/(phi(M)log X) protected prime translates belong to [X/2,X], with c_2 absolute. This avoids reliance on the polylogarithmic Siegel–Walfisz modulus range.

## 4. Exclude every competing prefix representation

For a nonunit R-z mod M, a prime n-z can only equal a prime factor of M, giving at most Y T omega(M) exceptional n in total, negligible compared with X/(phi(M)log X) since M=X^{o(1)}.

For the other competing shifts, use exactly the generation-61 uniform two-linear-form upper sieve for k in an interval of length H'=X/(2M)+O(1), on the forms Mk+R-h and Mk+R-z. They are distinct and primitive modulo M. The bound is

    C H'/(log H')^2 * (M/phi(M))^2 * w(z) + O((H')^(1/16)).

The underlying large-sieve argument and uniform treatment of small prime values are unchanged: the linear forms have one or two occupied residue classes at p not dividing M, and none at p dividing M. In this enlarged modulus range log H'~log X and H'=X^{1-o(1)}; the bound remains uniform. The main terms summed over the surviving indexed shifts, divided by the protected prime count, are O(Y A_M/log X)=O(eta). The summed remainder relative to that count is O(TY log X (H')^(-15/16))=o(1). Choose eta so that the main-term ratio is less than 1/4. At least half the protected translates then have no competing prefix representation. Finally phi(M)<=M<=exp((log X)^delta), which proves the claimed count with absolute c_1>0.

## Scope and regression

This gains one iterated logarithm in the lower bound on the least required Catalan index, at the cost of a weaker quantitative count than generation 62. Neither the weighted Chebotarev supply nor the upper-bound sieve has been formalized here; the written proof explicitly depends on those previous estimates. No universal positivity, counterexample, effective numeric threshold, actual exceptional-character computation, or independent analytic review is claimed.

Run node verify.mjs. The exact integer regression checks the splitting-index characterization against the full recurrence period and fast-doubling/divisor-reduction period, constructs mock conductors (not actual exceptional conductors), verifies that every subproduct after a single deletion avoids each conductor, and checks joint avoidance and weighted mass loss for every pair. It then reruns weighted CRT with every resulting deletion pattern, every selected row and both parities, checking the survivor list by independent full gcd filtering. The regression tests only finite algebraic mechanisms, not analytic distribution or constants.
