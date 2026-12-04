# Necessary coefficient ratios at every interval length

For positive k, let M(n,k) be the LCM of n+1 through n+k, let P(n,k) be their product, and let D(n,k) = P(n,k)/M(n,k). The Lean theorem `JSP550General.collision_coefficients` shows that any equal-LCM pair with n < m gives positive coprime coefficients a < b satisfying both

- `a·P(m,k) = b·P(n,k)`
- `a·b ∣ M(0,k)/k`

Disjoint intervals satisfy n < m. A search can therefore include every necessary ratio by factoring M(0,k)/k, distributing powers of each prime to at most one of the coprime coefficients, and keeping a < b. A product solution still has to satisfy the original LCM equality.

## Proof

Adding a new endpoint n+j+1 contributes the gcd of that endpoint with M(0,j) to the defect. Fix a prime p and one of its positive powers t. This power divides M(0,j) precisely when t ≤ j. Its contribution to the prime valuation of D(n,k) therefore counts indices i in the interval (t,k] for which t divides n+i. Denote that count by c(n,k,t).

The zero-start count is a lower bound for c(n,k,t). An upper bound is the integer quotient (k−1)/t. To see both bounds, discard the empty range t > k. For t ≤ k, the count equals the difference between the integer quotients (n+k)/t and (n+t)/t. The possible carry when adding n mod t to k mod t contributes zero or one. When t divides k this carry is zero.

Summing these inequalities over the positive prime powers and applying Legendre's formula for the prime valuation of a factorial gives

`D(0,k) ∣ D(n,k) ∣ (k−1)!`.

Since D(0,k)·M(0,k) = k!, the normalized defect D(n,k)/D(0,k) divides M(0,k)/k. Cancel the gcd of the two normalized defects at n and m. The remaining coefficients are coprime divisors of M(0,k)/k, so their product divides this integer. Strict increase of P(n,k) at fixed positive k gives a < b.

## Computing attainable defects

For T = M(0,k), the separately checked theorem `JSP550Periodic.defect_from_period` gives

`D(n,k) = [∏ over i=1,...,k of gcd(T,n+i)] / T`.

Its proof uses the fact that each integer from 1 through k divides an element of every k-term interval, so T divides M(n,k). It also proves D(n+T,k) = D(n,k). Sampling starts modulo T produces genuinely attainable defects. A finite sample only covers the ratios it includes.

The sources are `IntervalDefect.lean`, `GeneralDefect.lean`, `PeriodicDefect.lean`, and the interval prime-power helper in `Transport.lean`. These theorems supply necessary conditions for the unrestricted problem.
