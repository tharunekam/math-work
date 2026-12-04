# Extension to reduced center denominators eight and nine

For every length $k>0$, a disjoint equal-LCM pair cannot have reduced
center denominator $q\le9$. The cases $q\le7$ are documented in
DENOMINATOR_SEVEN.md. The additional cases use the same
selected-term estimate in DENOMINATOR_SIX.md, with a sharper constant
for the admissible slopes and a different explicit prime interval.

## A sharper uniform center ratio

Rosser and Schoenfeld (1962), Theorems 9 and 13, give
$\theta(x)<1.01624x$ and $\psi(x)-\theta(x)<1.42620\sqrt{x}$ for $x>0$.
For $k\ge80,000$, $\sqrt{k}>280$, so
$$
 \frac{\psi(k)}{k}<1.01624+\frac{1.42620}{280}<\log(25/9).
$$
The second inequality is checked using the rational exponential-series
upper bound in denominator_six_certificate.py.

For $1\le k\le80,000$, center_ratio_bound.py updates the integer $\lambda_k$
at every prime power and splits this finite interval into 1,837 consecutive
integer blocks $[a,b]$. For each block it verifies
$\lambda_b 9^a < a25^a$. Monotonicity of $\lambda_k$ and
$k(25/9)^k$ proves $\lambda_k/k<(25/9)^k$ throughout each block.
In all cases the reduced center slope of a collision satisfies $r<25/9$.
This bound excludes the slope exactly equal to $25/9$.

## Prime intervals and finite gaps

For $q=8,9$, enumerate the coprime $q<p<(25/9)q$. In the boxed
$m/k$ bound from DENOMINATOR_SIX.md, continue to use the original
unconditional constant $c=1.03883$ for $\psi(H)$. The largest rounded
upper bound is $18,369,554$ at $p/q=23/9$.

Ramaré and Saouter, Theorem 3, put a prime in
$(x(1-1/\Delta),x]$ for $x>10,726,905,041$, with $\Delta=28,314,000$.
If $m\ge10,726,905,041$, take $x=m\Delta/(\Delta-1)>10,726,905,041$.
Then a prime lies strictly above $m$ and at most
$m+m/28,313,999<m+k$. This precludes a collision.

For $m<10,726,905,041$ and $k\ge101$, rational_slope_gaps_v2.cpp
enumerates consecutive prime gaps with a segmented Eratosthenes sieve.
The segment uses $2^{20}$ byte flags; all numerical interval endpoints
are 64-bit integers. For an enclosing prime gap $a\le m<b$ the necessary
conditions include $101\le k\le b-m-1$ and $m<C_{p,q}k$, where each
$C_{p,q}$ is the certified rounded slope-specific bound. The sieve
processed 486,570,087 gaps, the largest of size 382. After the common
$k$ and size tests, 111,113,299 $(m,k)$ pairs remained. For each
eligible slope the exact doubled-center equation determines $n$.
Every surviving original interval pair was rejected by a prime having
different divisibility in the two LCMs. The receipt records the counts
by numerator and denominator.

For $5\le k\le100$ the existing exact denominator-complete receipts
include both $q=8$ and $q=9$ with every common center scale. Lengths
2 through 4 are checked directly up to their proven $m/k$ bounds.
Length 1 follows immediately from its two singleton LCMs.

A separate direct enumeration of the original LCMs and center fractions
through $m<300$ reproduces the per-direction counts in the segmented
checker. The certificate records the hashes of the earlier receipts
and both implementations.

~~~sh
c++ -std=c++17 -O3 rational_slope_gaps_v2.cpp -o /tmp/jsp677_rational_gaps
python center_ratio_bound.py > center-ratio-bound.json
python denominator_nine_certificate.py --binary /tmp/jsp677_rational_gaps \
  --out q9-all-lengths.json
~~~

* J. B. Rosser and L. Schoenfeld, *Approximate formulas for some
  functions of prime numbers*, Illinois J. Math. 6 (1962), 64–94,
  Theorems 9 and 13. https://doi.org/10.1215/ijm/1255631807
* O. Ramaré and Y. Saouter, *Short effective intervals containing
  primes*, J. Number Theory 98 (2003), 10–33, Theorem 3, p. 13.
  https://doi.org/10.1016/S0022-314X(02)00029-X
