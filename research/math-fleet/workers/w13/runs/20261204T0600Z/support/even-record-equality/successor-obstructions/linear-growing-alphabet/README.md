# Logarithmic prime-alphabet barrier with exact gap-eight attainment

New isolated support for the existing w13 owner. Root open. This improves the earlier sqrt(log n log log n) growing-alphabet obstruction to a linear logarithmic cutoff while preserving actual gap-eight equality and forcing an actual predecessor failure. No unproved prime-tuple assumption is needed. The finite inequality below replaces the old coarse product of a uniform exponent bound over the entire alphabet.

## 1. Uniform depth lemma

Write tau for the positive divisor count, P for a finite set of primes including 2, and S_P(m) for the full P-smooth part of m. Suppose n>8, n<=2^B, and for each p in P choose a positive depth a_p with p^a_p >= T, where T >= 8(B+1)^2+8. Suppose n=0 mod p^a_p for every odd p in P and n=-8 mod 2^a_2. For EVERY 0<j<n, we claim

    2 tau(S_P(n-j)) <= j+2,

strictly below j+2 when j>8.

For j<T-8, each retained valuation of n-j equals that of j for odd p and that of j+8 for p=2, since neither positive j nor j+8 can reach the corresponding modulus. Hence S_P(n-j) divides d_j=2^v2(j+8)*oddpart(j). The previously proved all-shift inequality 2 tau(d_j)<=j+2, strict for j>8, is in ../linear-gap-eight/README.md.

For j>=T-8 the following stronger estimate works even if arbitrarily many valuation transfers fail. Put O=tau(oddpart(S_P(n-j))), E=v2(S_P(n-j))+1. Every retained exponent e_p is at most B, since p^e_p divides a positive number <=2^B. For an odd prime p with v_p(j)<a_p we have e_p=v_p(j). For p>=5, (e+1)^2<=p^e for all e>=0: base e=0, and (e+2)^2<=4(e+1)^2<=p(e+1)^2. For p=3, (e+1)^2<=2*3^e: check e=0 and e=1, and for e>=1 use (e+2)^2<=3(e+1)^2. For an exceptional odd p with v_p(j)>=a_p, instead use (e_p+1)^2 <= (B+1)^2 <= p^a_p <= p^v_p(j). Multiplying gives O^2<=2*j (only p=3 can contribute a factor 2). There is no bound on the number of exceptional primes. Also E<=B+1. Thus

    (2 E O)^2 <= 8(B+1)^2 j <= j^2.

Consequently 2 tau(S_P(n-j))=2EO<=j, completing the all-shift proof. The same argument with n=0 at the prime 2 gives the ordinary wheel version, using tau(j) in the small-shift branch. The strict earlier comparisons here concern paired smooth-divisor scores, not actual records.

## 2. Logarithmic cutoff with an actual attaining prime and an actual violation

Let y run through sufficiently large powers of 2, take P={p prime: p<=y}, and choose a_p=ceil(8 log y/log p). Thus every p^a_p>=y^8. Let D=product_{p<=y} p^a_p and A=D/2^a_2. The elementary Chebyshev estimates theta(y)=O(y), pi(y)=O(y/log y) (also proved in ../../../../analysis/GROWING_PRIME_ALPHABET.md) give log D <=8 pi(y) log y + theta(y)=O(y). By Bertrand choose an odd prime ell between y and 2y. Impose on an attaining prime P0 the CRT conditions

    P0=-1 mod 2^(a_2-4),
    16 P0=-8 mod A,
    P0=1 mod ell.

These define a unit residue class modulo M=(D/16)*ell. The first condition uses a_2>=6, the second uses odd A, and ell is outside the alphabet. Linnik's unconditional least-prime theorem supplies P0<=C M^K with absolute C,K (see Xylouris, Acta Arith. 150 (2011), DOI 10.4064/aa150-1-4). Set n=16P0+8. Then n=-8 mod 2^a_2, n=0 mod A, and W=360360 divides n for large y. In particular n>=3^a_3>=y^8 and n grows without bound. Also B=ceil(log_2 n)=O(y), so T=y^8>=8(B+1)^2+8 for all sufficiently large y. Section 1 applies to every shift with the entire alphabet up to y. There exists absolute c>0 with y>=c log_2 n on this infinite sequence; restricting to primes <=c log_2 n cannot increase the smooth divisor count.

Actual equality holds at r=n-8=16P0 because P0 is an odd prime and tau(r)=10. At shift 24, write q=(P0-1)/6; this is integral since n is divisible by 3 and P0 is odd. The congruences n=-8 mod 64 and n=0 mod 9 give P0=3 mod 4 and P0=4 mod 9, so q is odd and not divisible by 3. Also ell divides q, and q>ell for large y since n>=y^8 and ell<2y. Hence q is composite and tau(n-24)=tau(96q)=12 tau(q)>=36>26. The real score at n-24 is at least n+12, so r is not an actual strict record despite surviving all the smooth-divisor comparisons. This is an infinite family, not a numerical sample or an existence proof for a Good endpoint.

## 3. Exact scope and engineering

The growing-alphabet theorem is ordinary mathematics using established Linnik, not a Lean-verified result. The accompanying Lean draft isolates the elementary exponent and squared-budget estimates; the full factorization/CRT/Linnik integration is not formalized. The independent arithmetic replays check finite instances of the local inequalities and valuation transfers, not the asymptotic theorem. The compiler is absent and the local Git checkout failed DNS; no new CI result or checker acceptance is asserted. The previous fixed-alphabet and gap-eight work is explicitly reused. No root claim, ownership change, or submission.

Residual gap: actual counts outside an alphabet of size O(log n), including the cofactors forced prime by the exact root. Neither this obstruction nor the prior conditional finite-prefix construction gives a Good endpoint. Future work should attack nonlocal cofactor/tail constraints rather than extend the same sieve with a logarithmic prime bound.
