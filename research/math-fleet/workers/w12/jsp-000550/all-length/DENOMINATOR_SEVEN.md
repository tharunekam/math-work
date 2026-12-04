# Extension to reduced center denominator seven

The bound in DENOMINATOR_SIX.md also gives a finite check for $q=7$.
Together the two certificates exclude every disjoint equal-LCM pair with
reduced center denominator at most seven, for every positive length.

The coefficient estimate $p/7<\exp(1.03883)$ leaves the coprime
numerators $8,9,10,11,12,13,15,16,17,18,19$. For each of these, let
$C_p$ be the integer obtained by rounding up the rational upper bound
used for the boxed estimate in DENOMINATOR_SIX.md. As recorded in
q7-all-lengths.json, the maximum is $816,844$ at $p=19$.

For $m\ge468,991,632$, Dusart's Corollary 5.5 supplies a prime
$s$ with
$$
 m<s\le m\left(1+\frac1{5000\log^2m}\right).
$$
The certificate verifies $e^{18}<468,991,632$ by a rational Taylor
bound. Since $5000\cdot18^2=1,620,000>816,844>m/k$, this prime
lies in the later block and exceeds every earlier entry. The corollary
explicitly makes its lower endpoint strict.

For smaller $m$ and $k\ge101$, the segmented Eratosthenes sieve in
denominator_seven_gaps.cpp lists all consecutive prime pairs $a,b$ up
to and including the first prime at least $468,991,632$. A candidate
with $a\le m<b$ must have $101\le k\le b-m-1$. The sieve processed
24,805,379 gaps, the largest of size 282, and 12,328,591 eligible $(m,k)$
pairs. For each surviving numerator, the checks $m<C_pk$ and
$2n+k+1=7(2m+k+1)/p$ enforce the proven size bound and the exact center
condition. All resulting interval pairs were ruled out by a prime with
different divisibility in the two LCMs. The implementation also has an
exact prime-power test in both directions for any survivor of that sieve.

For the remaining $k\le100$, lengths 5 through 25 are included in
the full-ratio determinant-strip receipts with denominator cap $10^{60}$.
Lengths 26 through 100 are included in the all-slope certificates with
denominator cap 12. These finite-denominator checks permit every common
scale. Lengths 2, 3 and 4 are checked directly at $q=7$ using $m<C_pk$,
and length 1 is immediate. The certificate records SHA-256 hashes for
the component receipts and checks their coverage and absence of hits.
An independent direct enumeration at $m<300$ matches counts by numerator
with the segmented sieve.

~~~sh
c++ -std=c++17 -O3 denominator_seven_gaps.cpp -o /tmp/jsp677_seven_gaps
python denominator_seven_certificate.py --binary /tmp/jsp677_seven_gaps \
  --out q7-all-lengths.json
~~~

P. Dusart, *Explicit estimates of some functions over primes*,
Ramanujan J. 45 (2018), 227–251, Corollary 5.5 on p. 242.
https://doi.org/10.1007/s11139-016-9839-4
