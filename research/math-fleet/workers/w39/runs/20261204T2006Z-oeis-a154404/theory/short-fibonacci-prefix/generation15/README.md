# Central binary valuation: a normalized exceptional-row bound

Generation 15 (2026-12-06). Written unconditional deduction from elementary digit counting and the earlier classical prime-sieve estimates. Scope: the registered indices s>=2, t>=1 and odd prime p. This is not a universal proof or a counterexample, and it is not Lean-verified.

## 1. Conditioning on central binary weight without the density loss

Put L=log X, u=log L, let T be the largest positive index with C_T<=X, and put Y=ceil(2+L/log 2), so T is comparable to L and T<=Y. Let m=floor(log_2(T+1)). Fix D>=0 and an integer w satisfying |w-m/2|<=D sqrt(m). Select exactly the rows

    A={1<=t<=T : popcount(t+1)=w},     J=|A|.

The binomial sandwich and Stirling calculation in [generation 12](../generation12/README.md) give J comparable (with D-dependent constants) to L/sqrt(u). This is a full central stratum, not an arbitrary subset of that stratum. By Legendre's formula its Catalan valuation is w-1.

For every odd prime q<=Y, we claim

    J_q := #{t in A : q does not divide C_t}
         <= C_D J exp(-c0 u/log q),                     (1)

with absolute c0>0 and constants uniform in q, X and the selected central weight. Unlike the bound for arbitrary moving sets in [generation 14](../generation14/README.md), this has no factor sqrt(u) from dividing by the size of the stratum.

Proof of (1). For any integer interval of H>=2 consecutive nonnegative integers, cover it by at most three aligned binary blocks of size 2^b, b=floor(log_2 H). On a block the high binary digits are fixed; the number of elements of any prescribed binary weight is at most binom(b,floor(b/2)). Thus the count in the interval is O(H/sqrt(log(2H))), uniformly in the initial point and weight (including intervals shifted by 1).

By the identity 2 C_t = 4 binom(2t,t) - binom(2t+2,t+1) and Kummer, q not dividing C_t implies either t or t+1 has every base-q digit at most (q-1)/2. Let k=floor(log(Y+2)/log q). For k<4, the desired bound follows from J_q<=J, enlarging the constant. For k>=4, put ell=floor(k/2) and H=q^ell. Then H^4>=Y+2, since 4ell>=k+1 and q^(k+1)>Y+2. Ignore all ell lowest base-q digits. In every block of q^k consecutive integers aligned at a multiple of q^k there are at most ((q+1)/2)^(k-ell) intervals of H entries satisfying the retained high-digit restriction. For the truncated range [0,Y+1] at most 2(Y+2)/q^k such big blocks are used.

For either j=t or j=t+1 with the no-carry condition, these intervals, translated by 1 in the first case and unshifted in the second, cover all possible j'=t+1. The uniform binary interval bound counts at most C H/sqrt(u) elements of weight w in each. Hence

    J_q <= C (Y+2)/sqrt(u) * ((q+1)/(2q))^(k-ell)
        <= C' L/sqrt(u) * exp(-(log(3/2))/2 * log(Y+2)/log q).

Absorb the bounded rounding loss from k>=log(Y+2)/log q-1. Divide by the lower bound J>=c_D L/sqrt(u) and use log(Y+2)=u+O(1). This proves (1), e.g. with c0=log(3/2)/4 for all sufficiently large X. The argument also applies, with uniform constants, to the union of any nonempty selection of complete central strata with the same fixed D, by summing the numerator and denominator. It does not assert independence of binary and base-q digits.

## 2. Consequences for prime witnesses

Take the prefix 2<=s<=K, with integer 4<=K<=u, and fix either target parity e. On [X/2,X] let r(n) count distinct prime summands from this rectangle with the specified parity. For a single central stratum the earlier first and second moment estimates in generations 12-14 give

    M=sum r(n) comparable to X K J/L,
    sum r(n)^2 << X K J^2 u/L^2.

These estimates are uniform; the first uses the ordinary PNT, the parity pattern, the twofold shift bound and quantitative collision localization, and the second uses the uniform two-prime sieve and short Fibonacci block singular-weight estimate of [generation 10](../generation10/README.md). Since J is comparable to L/sqrt(u), the second bound is O_D(XK).

Choose A>=1 and log Q=c0 u/A. When Q>=3 and X is large, split the odd primes <=Q into bands log Q/2^(i+1)<log q<=log Q/2^i. The sum of reciprocals of primes in any one band is bounded absolutely by Mertens' reciprocal-prime estimate (including the final truncated band). Equation (1) gives

    sum_{3<=q<=Q} J_q/(J q) <<_D sum_{i>=0} exp(-A 2^i) <<_D exp(-A).

For each indexed witness with q|(n-F_s), either q|C_t and p=q (at most KJ Q indexed exceptions over the small primes), or q does not divide C_t and p occupies the unit residue -C_t mod q. Brun-Titchmarsh uniformly bounds the latter by O(X/(qL)) per row and s, since Q<=L^c0. Thus the total mass of witnesses whose n-F_s has any odd prime factor <=Q is at most C_D M exp(-A)+KJQ. Here KJQ=X^{o(1)}=o(M); all uniform constants are independent of K and A.

Let U be the union over s of F_s-translates of the positive integers <=X coprime to the product W of all odd primes <=Q, intersected with [1,X]. A target outside U has only the preceding bad witnesses. Hence

    sum_{n outside U} r(n) <= C_D M exp(-A) + KJQ.
    |U| << X K/log Q + K W = O(X K A/u) + X^{o(1)}.

For the cardinality use complete residue blocks and Mertens' product estimate. Since log W<=Q log Q=o(L), the remainder is negligible. All these claims concern mass of distinct prime witnesses, bounded above by the indexed count for bad witnesses.

Fix epsilon>0 and take a sufficiently large constant A depending on D and epsilon. Then at least 1-epsilon of all first-moment mass is on O_{D,epsilon}(XK/u) targets. In particular the previous central-stratum concentration support O(XK log u/u) improves by log u. Taking epsilon=1/4, targets inside U with r(n)<tau, for tau=c_D J u/L, have mass at most tau |U|<=M/4 with a sufficiently small constant. The targets in U with r(n)>=tau carry at least M/2. Cauchy-Schwarz with the displayed second moment proves

    #{n of parity e with r(n)>=c_D sqrt(u)} >= c'_D X K/u.

This strengthens the generation 13/14 central-stratum lower multiplicity sqrt(u)/log u by a factor log u, on the same order of target count. For K=o(u) there is also a genuinely vanishing-density mass concentration: take A=sqrt(u/K), which tends to infinity, with log Q tending to infinity. Then |U|=O(X sqrt(K/u))+X^{o(1)}=o(X) and the mass outside U is o(M). This does not prove the total support is o(X) at every such K; low-count witnesses outside U can still occupy a positive proportion when M/X is large.

## 3. Sharp singular-weight order for central strata

For distinct indices t,j sampled uniformly in the central family, each marginal is uniform. Put f_q=(q-1)/(q-2), and w_sing(d)=product of f_q over odd prime divisors of the nonzero integer d. Because q dividing both Catalans implies q divides their difference,

    log w_sing(C_t-C_j) >= sum_{q<=Q, odd prime} log f_q
       - sum_{q<=Q, odd prime} log f_q * 1_{q misses C_t or C_j}.

The expectation of the subtracted sum is at most 6 sum J_q/(Jq), since log f_q<=3/q. Choose A a sufficiently large constant (depending on D and a desired exceptional fraction eta>0). Markov shows that the subtracted sum is <=1 except on an eta fraction of the ordered distinct pairs. Mertens gives product f_q comparable to log Q, hence w_sing(C_t-C_j)>=c_{D,eta} u on the other pairs. The uniform upper bound w_sing(d)<<u for 0<|d|<=X was proved in SPARSE-FIBONACCI-PREFIX.md. This gives exact order u for the average of the central-stratum Catalan difference weights. It removes the factor log u in the prior central lower bound.

In particular for H the distinct eligible shifts <=X of the fixed target parity, the sum over distinct ordered h,h' in H of w_sing(h-h') is Theta_D(K J^2 u), for 4<=K<=u. For the lower bound discard the O(1) rows C_t>X/2; the normalized exceptional bound still holds with adjusted constants since the remaining J' is comparable to J. All central Catalans are even for sufficiently large X. At least K/6 Fibonacci indices have the requisite parity, and their same-s pairs of these rows give shifts <=X because F_K=X^{o(1)}. Each ordered pair of distinct shifts occurs at most four times by the proved global shift multiplicity two. For the upper bound sum generation 10 equation (1), with exponent 1, over h and the other row; H<=KJ and K+u<=2u. No lower bound on true prime-pair coincidences is inferred from the singular factors.

## Verification and limits

The finite regression (audit.py) checks exact Catalan valuations and the no-carry implication, the block inventory, and the binary-weight interval and joint digit upper bounds. It is not a proof of the asymptotic estimates. The only new analytic ingredient is the normalized high-digit block bound (1); the moment and sieve estimates and references are explicitly inherited from the earlier W39 notes, including Montgomery--Vaughan's large sieve/Brun--Titchmarsh results. This written proof has not been independently reviewed or kernel-checked. The central positive-density support-scale gap u/log u versus u is not closed; the original universal Hou–Zeng conjecture remains unresolved.
