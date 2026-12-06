# A million-digit input bound for the first even Fibonacci example

The first even member of the recentered construction is $(1,260,7572528955128868381)$, with $h=8$, seed $n=5$, and index $j=3$. For **every** positive integer $x\le10^{1000000}$ the cubic product is a square at exactly these four inputs.

| Input | Nonnegative square root |
|---:|---:|
| 64 | 22895853992895 |
| 7224942370114920 | 27249511820405491043151419611250071 |
| 29125111365880262 | 220550749139481189006151898003795823 |
| 480906613931044787928 | 467948727119724980910542250374184962343641 |

The construction is due to the preceding [Fibonacci research packet](https://github.com/tharunekam/math-work/commit/99224dff3fbcecfd03d93631dd8cd6f09e374f1b). Here the largest coefficient exceeds the exact-integer range of binary64. All coefficients, prime factors and squarefree multipliers enter the verifier as arbitrary-precision integers. The factorization routine proves primality recursively from the complete factorization of $p-1$ and modular-order witnesses, and checks every product. Its preliminary probable-prime test selects candidates for those proofs.

## Square classes

For each solution write $1+a_i x=d_i y_i^2$ with $d_i$ squarefree. Primes in $d_i$ must occur in another $d_j$ and consequently divide $a_i-a_j$. The product of the three $d_i$ is a square. The existing mask construction with exact coefficients and the prime-power residue tests produce 48 classes. At each odd prime dividing a multiplier, $x_0$ modulo $p$ is forced. For $x=x_0+pT$, an unramified factor vanishing modulo $p$ forces its unique lift modulo $p^2$. The remaining ramified factors must be square classes at that lift. If no lift was forced, at most two nonconstant affine square-residue conditions remain: each allows $(p+1)/2$ values of $T$, so they have nonempty intersection. Ten classes survive.

Seven of the ten classes close at all positive heights. A split quadratic field reduces to divisors of $259^2$ and produces 64. The single-orbit solver treats the other six, including one high-degree-field projection whose positive norm-one unit has period two. For this last class the elementary integral cubic transformation makes the exponent cutoff smaller. If $y^2=(1+ax)(1+bx)(1+cx)$, set $U=abcx$, $Y=abcy$, and let $u=ab,v=ac,w=bc$. Then $Y^2=(U+u)(U+v)(U+w)$. With $L=u+v+w$, $X'=9U+3L$ and $Y'=27Y$, the result is monic short Weierstrass, with linear coefficient $81(uv+uw+vw)-27L^2$ and polynomial discriminant $3^{12}[(u-v)(u-w)(v-w)]^2$. The verified estimates in [the pronic proof](PronicFamilySpectrum.md) apply to these coefficients. At nonnegative Pell index $j$, the first norm coordinate satisfies $2^j\le H_j=2a_i a_k x+a_i+a_k<X'$. This gives a 220-digit upper bound for $j$. The residue sieve closes this class at stage 503 and recovers 29125111365880262. The ordinary single-orbit cutoff remains the default for all previous callers.

## The other three classes

For each remaining class use the coefficients $a=1,b=260$, put $k=b-a=259$, and let $H=2abx+a+b$. A solution gives $H^2-DV^2=k^2$. For $V=0$, $H=k$ implies $x<0$. For $V>0$, remove $g=\gcd(H,V)$, set $m=(k/g)^2$, and choose $z\bmod m$ with $z^2\equiv D\bmod m$ and $H/g\equiv z(V/g)\bmod m$. This congruence is legitimate since $V/g$ is coprime to $m$. Writing $V/g=C$ and $H/g=mA+zC$ gives a primitive fraction $A/C$ with

    |(√D−z)/m − A/C| = 1/[C²(H/V + √D)] < 1/(2C²).

Thus $A/C$ is a continued-fraction convergent. Its complete-quotient denominator must equal the alternating sign at that index, by the standard convergent norm identity also used in [the compact norm verifier](CompactQuarticFibers.md). Every one of the three fields has nine congruence lines. On all 27 lines the first 8,000,028 complete-quotient steps contain zero such norm events.

This count is sufficient: positive convergent denominators at least double every two steps after the initial pair. The code uses $10^h<2^{4h}$ with $h=10^6$ and includes the binary length of $2ab$ and additional guard bits. Beyond the final index the convergent denominator exceeds $H$ for every $x\le10^h$. The program uses exact integer recurrences, including arbitrary-precision complete quotients where the field exceeds the supported fixed-width range. For these three classes, inputs above the stated bound remain open.

Run `node verify-even-fibonacci.mjs` for the complete replay.
