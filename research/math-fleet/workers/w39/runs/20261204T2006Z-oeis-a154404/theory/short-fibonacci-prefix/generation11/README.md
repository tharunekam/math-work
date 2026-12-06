# Fixed binary Catalan valuation: sparse support and sharp prefix scale

This is a written deduction from W39 generation 10, not a Lean theorem or a decision of the original Hou–Zeng conjecture. Use the registered indices s>=2, t>=1 and an odd prime p. Fix an integer v>=0 and restrict Catalan indices to v_2(C_t)=v. Set L=log X, u=log L, and

    J_v(X) = u^(v+1) / ((v+1)! (log 2)^(v+1)).

For e in {0,1}, let A_{e,v}(K) count the integers s in [2,K] for which F_s has parity e if v=0, and parity 1-e if v>0. Let R(n) count indexed triples of this restricted family with s<=K, v_2(C_t)=v. If A_{e,v}(K)>0 and K=o(L/J_v(X)), then both the number of n in [X/2,X] of parity e with R(n)>0 and the number with R(n)=1 are

    (1+o(1)) X A_{e,v}(K) J_v(X)/(2 L).

If A_{e,v}(K)=0 both counts vanish. At the critical scale K~lambda L/J_v(X), for any fixed lambda>0, a positive proportion of each parity in every sufficiently large dyadic interval has such a witness. Thus this restricted support has density zero below that scale and positive lower density on it. The same critical-scale conclusion holds for the restriction v_2(C_t)<=v; the largest allowed valuation supplies the lower bound and dominates the sparse asymptotic. Further representations with other valuations or greater s are unrestricted.

## Proof

Legendre's factorial valuation formula gives v_2(C_t)=s_2(t+1)-1, with s_2 the number of ones in the binary expansion. The number B_v(T) of positive t<=T with v_2(C_t)=v is squeezed between binomial(m,v+1)-1 and binomial(m+1,v+1), where m=floor(log_2(T+1)). The subtraction permits exclusion of t=0. Consequently

    B_v(T) = (log_2 T)^(v+1)/(v+1)! + O_v((1+log T)^v).

For any fixed 0<theta<=1 the number of positive Catalans <=X^theta lies between c_theta L and C_theta L, from 2^(t-1)<=C_t<=4^t. Hence the corresponding valuation-v row count is J_v(X)+O_{theta,v}(u^v), including theta=1. The difference between the complete inventory and any such fixed short cutoff is O_{theta,v}(u^v). This does not assert uniformity as v or theta vary.

When A=A_{e,v}(K)>0, the Fibonacci parity period of length 3 gives A comparable to K, with absolute constants even for the small possible K. For the sparse regime, F_K=X^{o(1)}. All but O_v(u^v) eligible Catalan rows lie below X^(1/4); hence all except O_v(A u^v) eligible indexed pairs have shift h=F_s+C_t<=2 X^(1/4). For each such pair, the PNT on the translated interval [X/2-h,X-h] gives (1+o(1)) X/(2 L) odd primes uniformly. The omitted pairs each give at most pi(X)=O(X/L) contributions. Summing indexed triples, allowing only eligible parity, gives first moment (1+o(1)) X A J_v/(2L). The registered upper index bounds hold automatically, because F_s>=s-1, C_t>=t and p>=3.

We must subtract duplicate shifts and multiple actual primes. Strict monotonicity forces each equal-shift pair into the form F_b-F_a=C_d-C_c>0 with b>a>=2, d>c>=1. The inequality F_b<=3(F_b-F_a), following from the adjacent gap F_(b-2), and the Fibonacci growth ratio at least 3/2 show that each positive difference has at most three possible b, each determining a. Also C_d<=2(C_d-C_c)<=2F_K by the Catalan growth ratio at least two. Thus d=O(K), and both Catalan indices lie among O_v((1+log(2K))^(v+1)) rows. The number E of unordered equal-shift pairs is O_v((1+log(2K))^(2v+2)). This is o(A J_v) uniformly in the sparse regime: the ratio (1+log(2K))^(2v+2)/K is bounded for all K>=2 and J_v tends to infinity. Therefore replacing indexed pairs by distinct shifts, omitting shifts h>X, gives H=(1+o(1)) A J_v, and loses at most O(X E/L)=o(X A J_v/L) indexed contributions. Shifts with at least two indexed pairs affect at most O(X E/L) targets as well.

Write r(n) for the number of distinct eligible shifts h<=X with n-h an odd prime. For the off-diagonal second factorial moment use the uniform two-prime sieve and the short-block singular-weight estimate (1) of [generation 10](../generation10/README.md). Specifically, for each fixed h and each of the J=J_v+O_v(u^v) rows, apply (1) to the Fibonacci interval [2,K], b=h-C_t, k=1, omitting zero differences. All differences have absolute value <=2X (for large X). Summing over the rows and H choices of h, and overcounting repeated shifts harmlessly, gives

    sum_{X/2<=n<=X} r(n)(r(n)-1) << X H J (K+u)/L^2.

The normalized factor J(K+u)/L tends to zero since K=o(L/J_v), J~J_v and J_v u/L tends to zero for fixed v. This argument uses only the off-diagonal estimate from generation 10, which allows shifts up to X; the PNT estimate above used only small shifts. For integer r>=0, 0<=r-1_{r>0}<=r(r-1), and the number of targets with r>=2 is at most half the factorial moment. The first moment therefore gives the support and exact-one distinct-prime count. Removing the O(X E/L) targets hit by duplicated shifts also yields exact-one indexed count. This proves the sparse result including bounded K, and implies cumulative density zero by a direct cumulative first-moment upper bound (at most O(K J_v pi(X))) when K=o(L/J_v).

At K~lambda L/J_v use just the valuation-v Catalans <=X^(1/4). Their count J~J_v and all chosen Fibonacci values are X^{o(1)}. The rectangle has at least KJ/12 distinct eligible shifts of either parity by the sharp global multiplicity-two lemma already kernel checked in W39. Generation 10 equation (2) gives support on at least a constant times X K J/[L+J(K+u)], which is comparable to X; constants may depend on v and lambda. The same argument for all sufficiently large X gives positive lower cumulative density. For the union of valuations 0 through v, the lower strata have O_v(u^v) rows when v>=1, hence O_v(X K u^v/L) total representations; these are negligible relative to the sparse asymptotic for the largest stratum whenever its A>0. At the critical scale use the largest stratum alone. If its A=0 (only a small K can do this), apply the individual result to the largest stratum with A>0, or conclude no eligible pair if none exists.

## Scope and verification

This extends the v=0 result of generation 10 to every fixed binary valuation and to bounded valuation families. For v=0 the formulas agree with the earlier odd-Catalan theorem. For v>=1, even Catalans switch the required Fibonacci parity. The new critical prefix scale is log X/(log log X)^(v+1) up to a fixed multiplicative constant. The argument relies on the prior uniform short-block estimate, classical PNT and the same uniform two-prime upper-bound sieve; it does not assume independent prime events. The accompanying exact finite regression checks Catalan valuations by recurrence and digit count, binomial squeezes, parity eligibility, and collision counts with two enumerations. It is not an independent proof review or a kernel check. No claim of a full proof, counterexample, or priority outside the present branch is made.
