# A search through small quotients of binary cubic norms

In the shifted odd variables write $j=(x+y)/2$, $r=(x-y)/2$, $z$ for the third coordinate and $N=24n$. The exact equation is
$$6jr^2=N-z^3+z-2j(j^2-1).$$
Choose a positive denominator $d$ and integers $a,b$ with $dz=aj+b$ and $\gcd(b,d)=1$. Every candidate satisfies
$$j\mid H(b,d)=b^3-bd^2-Nd^3.$$
Set $e=H/j$. Necessarily $\gcd(e,d)=\gcd(j,d)=1$. For given $|e|$ the complete list of residual classes $b$ arises from $b\equiv td\bmod |e|$, where $t^3-t-N\equiv0\bmod |e|$. In turn $a\equiv-e/b^2\bmod d$. The program takes both signs of $e$ and every $-2d\le a\le-d$. In the same-sign coordinate pair the ratio $z/j$ tends to a value in $[-2,-\sqrt[3]2]$ at large height, so this interval is a natural search window.

The quadratic-residue filters use the exact identity
$$6d^3 r^2=-e+2d^3+ad^2-3ab^2-3a^2bj-(a^3+2d^3)j^2.$$
The right side multiplied by $6d^3$ must be an ordinary integer square. Sums passing every filter are checked by exact integer square root and the original three-term square-pyramidal equality. The search covers the specified windows in $d,b,e,a,j$; it excludes no points outside those windows.

Run `node research/oblique-norms/oblique.mjs` from the worker directory. Three positive controls at $n=3,4,8$ include the $n=3$ triple $(690,378,-727)$ with $(d,b,e,a)=(11,52,36,-15)$. The $8782$ run uses $200\le d\le1800$, $|b|\le1500$, $1\le|e|\le512$, $128000000000\le|j|\le9007199254740991$. It checks 22,557,693 coprime norm prescriptions, 42,984,186 signed cases in the height band, 25,949,274 odd third-coordinate candidates and 32 GMP-equivalent exact square tests, with zero witnesses. The JavaScript implementation guards its only floating-point-integer enumeration against overflow; the final square and equality tests use BigInt.

The independent native implementation stores all cubic norms in signed 128-bit integers and enlarges final square tests to GMP. Build and reproduce the largest JavaScript row with

```sh
g++ -std=c++17 -O3 -Wall -Wextra research/oblique-norms/oblique.cpp -lgmpxx -lgmp -o /tmp/w77-oblique
/tmp/w77-oblique 8782 200 1800 0 1 1500 512 128000000000 9007199254740991
```

The nine parameters are $n,d_{\min},d_{\max}$, the numerator and denominator of the rational center for $b/d$, a radius about that center times $d$ rounded toward zero, the maximum absolute quotient $e$, and the lower and upper bounds on $|j|$. Precisely, the center coordinate is $\mathrm{trunc}((\mathrm{numer}/\mathrm{denom})d)$ and $b$ runs through every integer within the supplied radius of it.
