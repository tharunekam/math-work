# Independent root review of the derivative regions

Reviewed 2026-12-03 08:32 UTC. Scope: mathematical argument only; not a Lean
or official OMA checker acceptance. The full original conjecture is unresolved.

## First obstructed prefix layer

Reviewed `../contraction/first-prefix-layer.md`. The exact degree B agrees with
the earlier support bound for 0 <= k <= n-3. Since 2k+2 < 2n-2, each lower
factor must take the complement term, and each upper factor must take its pure
power. The residual exponent on each upper cumulative variable is 2(n+k).
The prefix upper bound uses only coefficientwise x_i <= b, so it is legitimate
under the full ordered substitution. Keeping the upper terms of T gives the
stated coefficient P_d. Its mass is q^(r-1) binom(n(r-1),d), and symmetry plus
integer balancing/Muirhead dominates the balanced rectangular monomial.

The remaining binomial estimate is valid in both regimes. If d >= r-1, both
d and N-d are at least r-1, so unimodality applies. If d < r-1, N/d > n,
d >= n, and q >= n/2; n^n >= 2^(2n-3) for n>=4. The final mass inequality
also holds. No sign error or lost normalization was found. The pair k=n-2
is excluded as stated; higher prefix layers remain unresolved.

## Growing near-diagonal region

Reviewed `../contraction/near-diagonal-moments.md`. The L and Z masses are
r(n-1) and n(2n-1)/2 respectively. The multinomial lower bound has the correct
trial count r-1 and the product-loss factor is exactly at most 3d^2/(2n).
The Z exponents follow the complement choices, and the auxiliary V variables
satisfy E_i/n <= V_i(1+xi_+) even when xi is negative.

The opposite-monotonicity product-measure correlation inequality applies to
all the other-coordinate factors together, while the pair factors are
oppositely monotone in the independent uniform index J. Their moments are
bounded by (1+3^m)/2, and the Touchard-moment induction is valid for all m>=0.
The symmetric-binomial moment generating function gives the stated exponential
bound. At d^2/n<=1/16 the upper multiplier simplifies to

    (124/225)*(1/2+32/31) = 38/45 < 29/32.

The d=0 case holds also for n=3. The all-coordinate mean-contraction identity
multiplies Q by two positive degree-one gap polynomials; coefficient induction
therefore yields the asserted original-G region s<=2+floor(sqrt(n)/4).
No gap in this argument was found. It proves a growing family of coefficients,
not the unrestricted polynomial comparison.
