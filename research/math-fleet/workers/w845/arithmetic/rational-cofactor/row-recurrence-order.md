# A necessary order for recurrences in the nine individual rows

Suppose each of the nine sign rows satisfies an eventual linear recurrence with polynomial coefficients over the rationals. Any flat nine-row product then requires at least one row of order **at least 10**. If r_k is any such recurrence order in row k, one also has Σ k r_k ≥ 218. In particular these conclusions allow nonconstant polynomial coefficients and arbitrary finite preperiods.

For a finite-alphabet sequence satisfying Σ_i p_i(n) a_(n+i)=0, any fixed finite word either makes the polynomial on the left identically zero or can occur at only finitely many sufficiently large n. There are only finitely many words. Choose a rational point t where the leading recurrence coefficient is nonzero. Past the exceptional occurrences, the sequence obeys the constant-coefficient recurrence with coefficients p_i(t). Its finite recurrence states then repeat. Thus its tail is periodic, with reduced denominator of degree at most the original recurrence order. The row generating function, including its preperiod, has the same reduced denominator as the tail. It is a product of distinct cyclotomic polynomials normalized at zero. The full denominator divides the product of these row denominators evaluated at X^k. The weighted order inequality follows from the companion Fourier-degree theorem in this directory.

For the maximum-order assertion, suppose every row has order at most nine. Its rational generating function reduces to 1/(1−X) in characteristic two because all its entries are signs. Thus its reduced denominator includes at least one orbit of power-of-two order (including order 1). For an input pole of order n with odd part greater than 1 this costs at least φ(n)+1 degrees in total. If ζ is a pole of order q after substituting X^k into a row, then q/gcd(q,k) is the order n of the original pole.

The integer partition-parity word has a nonzero primitive frequency of order 10080 by the exact computation in fourier-degree-bound.md. Since that word is the pointwise square of the flat output, some two output frequencies multiply to an element of order 10080. Every such output frequency, or its inverse, must be supplied by a row denominator. For maximum row rank nine only four viable pairs of originating poles remain after the preceding degree checks:

| First row and original order | Second row and original order | Two product orders |
|---|---|---|
| 7, 9 | 8, 20 | 63, 160 |
| 7, 18 | 8, 20 | 126, 160 |
| 8, 20 | 9, 7 | 160, 63 |
| 8, 20 | 9, 14 | 160, 126 |

The enumeration is finite since φ(n)² ≥ n/2. Indeed every odd prime-power factor separately satisfies φ(p^a)²≥p^a, and the prime 2 contributes a factor at worst one half. The companion script enumerates all n≤162 and all q≤kn, then tests product orders component by component. This overcounts allowable pole pairs and still forces row eight to have a primitive twentieth-root orbit.

That orbit costs eight degrees. The required additional power-of-two orbit must therefore have degree one, so row eight would have exact reduced denominator Φ₂₀ times Φ₁ or Φ₂. This is impossible for a sign sequence. Its periodic tail is u(n)+v(n), where u is a nonzero multiple of 1 or (−1)^n and the primitive twentieth-root component satisfies v(n+10)=−v(n). The average of the signs at n and n+10 equals u(n), hence belongs to {−1,0,1}. Since u is nowhere zero, the two signs agree everywhere, forcing v to vanish. Independently the recurrence exhausts all 512 initial words for each of the two denominators and permits only two sign sequences, each using the low orbit alone. For maximum row rank at most eight the primitive-frequency test already leaves zero pairs.

This restricts the structure of any solution. It does not decide the unrestricted nine-row problem.
