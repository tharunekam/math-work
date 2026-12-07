# Signed total-index interval for 8782

Let \(P(a)=a(a+1)(2a+1)/6\), \(s=2(a+b+c)+3\), and \((j_1,j_2,j_3)=(a+b+1,b+c+1,c+a+1)\). Expanding the cubic gives
\[
j_1+j_2+j_3=s,\qquad 24j_1j_2j_3=s^3-s-24n .
\]
For odd \(s\) the two equalities recover the three indices, up to permutation, as \((s-2j_i-1)/2\).

The computation tests each odd \(s\) with \(|s|\le65{,}000{,}001\) for \(n=8782\). For a fixed \(s\), let \(d\) be the least absolute value of the three factors. When their product \(C=(s^3-s-24n)/24\) is nonzero, \(d\) is positive, divides \(C\), and satisfies \(d^3\le |C|\). For each such \(d\) and both signs \(x=\pm d\), the remaining factors have sum \(s-x\) and product \(C/x\). Their existence requires the quadratic discriminant \((s-x)^2-4C/x\) to be a nonnegative square of the correct parity. All product, divisor, and discriminant decisions use exact integers. Floating-point square- and cube-root estimates are adjusted using exact integer inequalities.

The segmented sieve factors out every prime that can occur in a candidate divisor. For primes \(p>3\), it computes all roots of \(X^3-X-24n\) over the prime field, starting with its greatest common divisor with \(X^p-X\). For \(p=2,3\), it evaluates \(P(e)-n\) over a complete period of \(6p\) in \(e=(s-1)/2\). It forms all eligible divisors from the resulting prime powers. A direct divisor scan agreed on all 161,593 eligible positive divisors through \(|s|\le32767\). A second sieve using direct enumeration of every prime-field root agreed on all 1,117,036 eligible positive divisors through \(|s|\le195001\). Positive controls at \(n=15\) recovered six known or directly verifiable representations.

Across 65,000,002 odd totals the four consecutive runs found 540,486,022 eligible positive divisors and tested 1,080,972,044 signed discriminants. Zero products and eligible square discriminants both had count zero. Consequently every integer representation of 8782 satisfies \(|2(a+b+c)+3|\ge65{,}000{,}003\). This is an executable finite computation on the total of the three indices, valid for arbitrarily large individual indices.
