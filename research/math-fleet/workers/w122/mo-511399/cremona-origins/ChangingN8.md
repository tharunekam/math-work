# All positive inputs on the eighth varying-parameter curve

The curve \(y^2=(1+x)(1+767x)(1+85036152589754692x)\) has exactly four positive integer inputs.

| \(x\) | Positive \(y\) |
|---:|---:|
| 528 | 98,075,781,632,929 |
| 624 | 125,986,652,080,225 |
| 2,297 | 889,274,038,887,900 |
| 110,868,517,066,172 | 9,427,832,134,638,824,385,001,011,479,025 |

The inputs agree with the four [family formulas](../b18-unit/ChangingFamily.md). The calculation also covers \(x=0,y=1\).

## From a Pell solution to a norm-one element

For the first two coefficients take \(b=767,\ k=(b-1)/2=383,\ U=bx+(b+1)/2\) and \(D=bd_3\), where \(1+a_i x=d_i z_i^2\). Set \(V=\gcd(d_1,d_2)z_1z_2\). Then \(U^2-DV^2=k^2\) and \(\rho=(U+V\sqrt D)/k\) has norm one. At each odd prime ramifying in \(D\), its residue is \(+1\) if the prime divides \(d_2\), and \(-1\) if the prime divides \(b\) or \(d_1\). This follows by substituting in \(U/k\).

Of 32 square classes, eight are eliminated by the [integral-unit criteria](ChangingN9.md). In two additional classes the candidate has denominator 383. The following argument handles both. The certificate verifies that \(D\) is squarefree, \(D\equiv3\bmod4\), \(k\) is prime, and \(k\nmid Dd_1d_2\).

If \(k\mid U\), then \(k\mid 1+x,1+bx\) since \(b\equiv1\bmod k\). Both valuations are positive and even, whereas their difference \((b-1)x\) has valuation one. Hence \(k\nmid U\). The norm equation forces \(D\) to be a nonzero square modulo \(k\). In the ring of integers \(\mathbb Z[\sqrt D]\), the numerator \(U+V\sqrt D\) has norm \(k^2\) and the conjugate primes above \(k\) cannot both divide it. Consequently the two valuations of \(\rho\) are \(\tau,-\tau\) with \(\tau\in\{1,-1\}\), and its valuations at all other finite primes vanish.

Use signed products of convergents as in the [ramified-unit proof](RamifiedUnitSieve.md) to build a norm-one integral unit \(\eta\) and a norm-one element \(\beta\) supported above \(k\), with oriented valuation \(m\ne0\). In the second relation we require all split valuations outside \(k\) to cancel. Then \(\sigma=\rho^m/\beta^\tau\) is an integral unit of norm one for one of the two signs. The residues of \(\sigma\) at ramified primes are determined by those of \(\rho,\beta\), independent of \(\tau\).

The nonconstant ramified sign vector of \(\eta\) determines the parity of the free exponent in the norm-one unit group \(\{\pm\epsilon^j\}\). Thus the signs of \(\sigma\) require it to have the form \((-1)^s\eta^e\epsilon^{2j}\) for fixed \(s,e\in\{0,1\}\). In each row the square of \(\eta\) attains the full possible simultaneous cyclic image of all unit squares over the listed test primes.

| \(d_2\) | Terms for \(\eta,\beta\) | \(m\) | \(e,s\) | Test primes | Square-image order |
|---:|---:|---:|---:|---:|---:|
| 62411855111746 | 34, 33 | −19154 | 0, 0 | 28 | 102960 |
| 42253988864474 | 42, 39 | −3446 | 1, 0 | 11 | 13860 |

At each test prime, the [finite-group verifier](cyclic-unit-classes.mjs) parametrizes every norm-one pair via the lines through \((-1,0)\), including that point separately. It keeps the real coefficients of the \(m\)-th powers of pairs from which \(U=k\,\mathrm{Re}(\rho)\) yields a solution of the three square-class equations modulo the prime. It then tests \(\beta^{\pm1}(-1)^s\eta^e(\eta^2)^j\) against these sets. Neither orientation leaves a common exponent. The [certificate](changing-n8-certificate.json) contains all convergent labels, signed powers and prime lists. Two separate enumerations, using generators and the rational parametrization respectively, excluded both orientations.

## Absolute height bound and index computation

The [common verifier](changing-fiber-verify.mjs) enumerates 52 sequences across the remaining 22 classes. Nine continued fractions use exact modular norm enumeration, with the longest period 89308476. Eight sequences survive the index sieve modulo 720720. Lifting each yields an index divisor of 226 digits, using 6075 lift-prime tests in total.

Write \(c=85036152589754692,\ P=bc,\ S=b+c+bc,\ X=9Px+3S,\ Y=27Py\). The driver checks \(0<-4A^3-27B^2<10^{119}\) and \(|A|<10^{42}\). In [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2), \(c_1<10^{71}\) and \(c_2<10^{90}\), so \(\log\max(|X|,|Y|)<10^{213}\). Both Pell transforms satisfy \(2U<X\), bounding every nonnegative Pell index by \(10^{213}\). The surviving representatives give precisely the table.

~~~sh
node complete-changing-n8.mjs
~~~
