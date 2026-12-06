# All positive inputs on the seventh varying-parameter curve

For \(b=587\) and \(c=17034164864536747\), the curve \(y^2=(1+x)(1+bx)(1+cx)\) has exactly the following positive integer inputs.

| \(x\) | Positive \(y\) |
|---:|---:|
| 399 | 25,233,836,933,320 |
| 483 | 33,600,833,546,764 |
| 1,757 | 232,949,016,463,680 |
| 29,019,020,212,157 | 494,314,774,501,206,467,093,462,633,280 |

The four inputs belong to the [varying-parameter family](../b18-unit/ChangingFamily.md). The calculation below excludes additional inputs of every height.

## Reduction at a prime dividing a coefficient difference

Write \(1+a_i x=d_i z_i^2\) with positive squarefree \(d_i\). For an odd prime \(p\) dividing \(a_j-a_i\), let \(e=v_p(a_j-a_i)\). Suppose \(v_p(d_i)=v_p(d_j)=\delta\) and \(e\) has parity different from \(\delta\). Then the product \((d_i/p^\delta)(d_j/p^\delta)\) must be a quadratic residue modulo \(p\).

Indeed, if either linear factor is divisible by \(p\), both are and \(x\) is a unit at \(p\). Their difference then has valuation \(e\). The two valuations both have parity \(\delta\), so neither equals \(e\). They must equal one another and be smaller than \(e\). After division by that common power, the two remaining units are congruent. If neither factor is divisible by \(p\), they are already congruent units. Removing the square factors gives the claimed residue condition.

On this curve the initial congruences, together with the ordinary test modulo 281 and the valuation test at \(p=15919\mid c-1\), leave fourteen square classes. The [common verifier](changing-fiber-verify.mjs) derives these classes directly from the three coefficients.

## Two exclusions using simultaneous unit images

Two classes have \(d_1=1417095487027049\), divisible by 293, and give an integral norm-one unit with real coefficient \((587x+294)/293\) in the appropriate quadratic field. The weighted convergents and test primes are in the [certificate](changing-n7-certificate.json). The [simultaneous square-unit argument](ChangingN9.md) applies in each case, allowing the scalar sign determined by the ramified signs.

| \(d_2\) | \(d_3\) | Convergents | Largest index | Test primes | Order of the square image |
|---:|---:|---:|---:|---:|---:|
| 20004100633 | 330204437198560661033 | 34 | 8638 | 14 | 40040 |
| 5671602619669426 | 93620222443410315737398226 | 41 | 343846 | 19 | 360360 |

In each row the known unit square attains the least common multiple of the local square-group orders. Testing its entire cyclic image against the three equations eliminates every exponent.

## The remaining twelve classes

For the class \((1417095487027049,341638,5639362927896038)\) the positive norm-one continued-fraction calculation takes 117553252 steps. The three seed sequences are excluded respectively at moduli 19, 11 and 11. Modular convergent arithmetic verifies the full traversal and the seeds without storing the enormous fundamental unit.

Across the twelve classes there are 24 sequences. The sieve modulo the index divisor 720720 eliminates sixteen of them. On each of the eight remaining sequences it lifts the signed initial representatives from \(\{0,1,-1\}\) through 98 index primes with multiplicity, producing a 221-digit divisor. The eight branches use 5950 lift-prime tests.

Put \(P=bc,\ S=b+c+bc,\ X=9Px+3S,\ Y=27Py\). For the short model the driver computes \(0<-4A^3-27B^2<10^{115}\) and \(|A|<10^{40}\). Thus in [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2), \(c_1<10^{68}\) and \(c_2<10^{86}\), giving \(\log\max(|X|,|Y|)<10^{215}\). In both Pell transforms \(2U<X\), so every nonnegative seed exponent is below \(10^{215}\). Evaluating the remaining indices gives the table and \(x=0,y=1\).

~~~sh
node complete-changing-n7.mjs
~~~
