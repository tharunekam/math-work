# Sparse support for arbitrary moving Catalan rows and growing binary valuations

Written deduction, not a Lean result or a resolution of the original target. Registered indices are s >= 2, t >= 1, and p an odd prime. This generalizes the fixed-valuation result of [generation 11](../generation11/README.md). The previous uniform short-block weight estimate and quantitative collision bound are the analytic inputs, in addition to ordinary PNT and the uniform upper-bound sieve already cited in generation 10.

## The moving-row theorem

Let L = log X, u = log L. For each X choose any set T_X of J=J(X) distinct indices t>=1 with C_t<=X. Assume J tends to infinity and Ju=o(L). Let K=K(X)>=4 be an integer and use precisely the Fibonacci prefix 2<=s<=K. For e in {0,1} let

    P_e = #{(s,t): 2<=s<=K, t in T_X, F_s+C_t == 1-e (mod 2)}.

This is an indexed count before removal of shifts exceeding X. For n in [X/2,X] of parity e define r_idx(n) to be the number of registered indexed witnesses with these restricted rows and prefix. Then:

1. If K=o(L/J), both the number of n of parity e with r_idx(n)>0 and the number with r_idx(n)=1 are asymptotic to X P_e/(2L).
2. If K~lambda L/J with fixed lambda>0, the represented support has size at least c_lambda X for each parity, for all sufficiently large X.
3. These are uniform statements for the selected moving row sets, not just fixed valuation strata or initial Catalan prefixes. In particular K~L/J is a sharp dyadic support scale for this family (zero proportion below it, positive proportion at it). Above that scale monotonicity in the Fibonacci prefix preserves the lower bound.

The exact-one statement concerns only this restricted family and excludes no witness elsewhere in the full equation.

## Proof

Throughout K=O(L/J). Because the parity of Fibonacci values has period three, with one even and two odd entries, the prefix 2..K contains at least K/6 values of each parity when K>=4. Hence KJ/6 <= P_e <= KJ. Also F_K<=2^K=X^{o(1)}.

Set delta=exp(-sqrt(J)). By C_{t+1}>=2 C_t for t>=1, at most 1+sqrt(J)/log 2 Catalan rows can lie in (delta X,X], regardless of the choice of T_X. Their indexed pair count is O(K sqrt(J))=o(P_e). Every other pair has h=F_s+C_t<=F_K+delta X=o(X), uniformly. For large X all such shifts satisfy h<=X. The ordinary prime number theorem gives (1+o(1))X/(2L) odd primes p with p+h in [X/2,X], uniformly for h=o(X). Every indexed edge pair contributes at most pi(X)=O(X/L), even if its shift exceeds X. Summing proves

    sum r_idx(n) ~ X P_e/(2L).

The sum is over the dyadic interval; parity is automatic from h==1-e.

For equal shifts with different indexed pairs the indices cannot coincide in either coordinate, by strict increase. Orient a collision F_b-F_a=C_d-C_c>0. Then C_d<=2(F_b-F_a)<=2F_K; the common shift is <=3F_K. The quantitative collision bound in [QUANTITATIVE-COLLISIONS.md](../../parity-and-distinct-primes/QUANTITATIVE-COLLISIONS.md), E(Y)=O((log(2Y))^(2/3)), thus bounds all collision pairs in this rectangle by O((1+K)^(2/3))=o(P_e). This also bounds the number of multiply indexed shifts and the excess of indexed pairs over distinct shifts. It follows that the number H of distinct eligible shifts h<=X satisfies H~P_e. For r(n) counting prime witnesses from distinct shifts, the sum of r_idx(n)-r(n) is at most pi(X)E(3F_K)=o(XP_e/L). Consequently

    sum r(n) ~ XP_e/(2L) ~ XH/(2L).

Distinct h at fixed n yield distinct odd prime values. For nonzero d let w(d) be the product of (1+1/(q-2)) over odd prime divisors q of d. The uniform two-prime upper-bound sieve used in [generation 10](../generation10/README.md), eq. (2) and its proof, bounds the contribution of a distinct ordered pair h,h' by O(X w(h-h')/L^2); the off-diagonal bound there permits shifts up to X, even if they are not O(X^theta). For each fixed h and t in T_X, apply generation 10 eq. (1), k=1, to the consecutive prefix with b=h-C_t, omitting zero differences. All |b-F_s|<=2X for large X because h,C_t<=X and F_K=o(X). Therefore the off-diagonal second factorial moment satisfies

    sum r(n)(r(n)-1) << X H J (K+u)/L^2.

Overcounting the other shifts via all indexed pairs is harmless. If K=o(L/J), then J(K+u)/L=o(1). Thus both sum(r-1_{r>0}) and the number of targets with r>=2 are o(XH/L), by the elementary inequalities r-1_{r>0}<=r(r-1) and 2*1_{r>=2}<=r(r-1). The indexed count differs from the distinct count only on targets having a multiply indexed shift. There are at most pi(X)E(3F_K)=o(XH/L) such targets. This proves both asymptotics, including bounded K>=4.

If K~lambda L/J, the first moment is comparable to X, while sum r(n)^2=O_lambda(X) because J(K+u)/L=O_lambda(1). Cauchy-Schwarz gives support >= (sum r)^2/sum r^2 >>_lambda X. This proves the critical-scale statement. All estimates remain valid when the chosen rows change with X and include rows near the endpoint: only a vanishing proportion of pairs have h not o(X). No uniform positive proportion for the unrestricted full target is inferred to imply positivity at every integer.

## Application: valuations proportional to the binary index length

Fix alpha in (0,1), alpha != 1/2. Let k=floor(alpha log_2 L) and v=k-1. For sufficiently large X, choose precisely the rows with v_2(C_t)=v and C_t<=X. Write T=max{t:C_t<=X} and m=floor(log_2(T+1)). Since 2^(t-1)<=C_t<=4^t, T is comparable to L and m=log_2 L+O(1). Legendre's identity v_2(C_t)=popcount(t+1)-1 gives the exact count J of numbers in [2,T+1] with k ones. The interval contains [2,2^m-1] and is contained in [0,2^(m+1)-1], so

    binom(m,k)-1_{k=1} <= J <= binom(m+1,k).

In the present application k=alpha m+O(1) and k tends to infinity. Stirling's formula, uniformly when the ratio k/m stays away from 0 and 1, gives

    J = Theta_alpha(L^{H_2(alpha)}/sqrt(u)),
    H_2(alpha) = -alpha log_2 alpha -(1-alpha) log_2(1-alpha).

Indeed binom(m,k) is comparable to 2^{m H_2(alpha)}/sqrt(m), since replacing k/m by alpha changes mH_2 by a bounded amount; the same reasoning applies to m+1. Since 0<H_2(alpha)<1, J tends to infinity and Ju=o(L). The critical prefix length is therefore

    K_crit = Theta_alpha((log X)^{1-H_2(alpha)} sqrt(log log X)).

Below this scale the exact-one and support asymptotics are those of the theorem, using the actual row count J (not an invented limiting constant despite the binary floor). At this scale every fixed positive multiple gives positive dyadic support. For these growing positive valuations every row is even; P_e=J*#{2<=s<=K : F_s == 1-e (mod 2)}. This is a sharp scale for an entire continuum of moving valuations, rather than the previous fixed-v polynomial in log log X.

## Application: moderately off-central valuation bands

Let m be as above, let k/m tend to 1/2, and suppose for some fixed epsilon>0 that

    |k-m/2| >= sqrt((1/4+epsilon) m log m).

The same binomial sandwich shows J tends to infinity. For M=m+1, Stirling and the elementary entropy inequality log 2 - [-x log x-(1-x)log(1-x)] >= 2(x-1/2)^2 give

    J <= C 2^M M^{-1/2} exp(-2(k-M/2)^2/M).

The entropy inequality follows by two derivatives, since 1/x+1/(1-x)>=4, and equality and zero first derivative hold at x=1/2. For sufficiently large m the assumed deviation implies 2(k-M/2)^2/M >= (1/2+epsilon) log m, the shift of the center by 1/2 being negligible. As 2^M=O(L), we have Ju/L=O(m^{-epsilon}), so the same sharp scale L/J and exact-one asymptotic apply. At the central stratum k=m/2+O(1), the sandwich instead gives J comparable to L/sqrt(u), and Ju/L is comparable to sqrt(u), not o(1). The proof deliberately makes no sharp-scale claim there. The first moment does give zero dyadic proportion for K=o(sqrt(u)); the prior second moment gives positive support for K comparable to u, leaving a genuine central-regime gap.

## Limits and regression

The two analytic estimates are explicitly inherited from the prior written proofs. The near-collision estimate is used only through the smaller cutoff 3F_K. No new independent analytic review or Lean kernel verification is claimed. The finite regression checks exact Catalan recurrences, the binomial formula, valuation identity, digit-DP counts, binomial inequalities, parity lower bounds, and collision localization in arbitrary moving-row examples. It cannot certify the asymptotics. Run python3 audit.py to reproduce audit.json. The original universal conjecture remains open; this establishes neither a proof nor a counterexample for it.
