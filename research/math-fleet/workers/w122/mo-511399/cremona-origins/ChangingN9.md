# All positive inputs on the ninth varying-parameter curve

For \((a,b,c)=(1,971,350802824896851115)\), the complete positive solution set of \(y^2=(1+x)(1+bx)(1+cx)\) is as follows.

| \(x\) | Positive \(y\) |
|---:|---:|
| 675 | 323,905,712,949,676 |
| 783 | 404,632,940,369,896 |
| 2,909 | 2,896,219,334,998,080 |
| 361,279,943,251,133 | 126,738,024,671,071,517,531,507,356,063,296 |

All four inputs are [known family marks](../b18-unit/ChangingFamily.md). Fourteen square classes survive the initial congruences. Three give an integral norm-one unit with constant coefficient \(U/485=(971x+486)/485\). Each of these has \(d_1=29203462079466665\); the three cases are as follows.

| \(d_2\) | \(d_3\) | Terms in relation | Largest index | Final test |
|---:|---:|---:|---:|---|
| 937990 | 116452568374615526 | 41 | 2256 | Square-unit images at 18 primes |
| 178287042265 | 22134547254952484181161 | 36 | 41517 | Ramified signs |
| 116853962963579890 | 14507557769124486896921629586 | 38 | 367953 | Ramified signs |

As in [the sixth specialization](ChangingN6.md), the signed relations give integral units. For the second row the certified unit has signs \((-,+,-)\) at \(971,60213323875189,967\), while a solution requires \((-,-,+)\). For the third row the unit has signs \((+,+,-)\) at \(971,41,7993\), while a solution requires \((-,+,+)\). The [ramified sign criterion](RamifiedUnitSieve.md) excludes both.

## A congruence obstruction when the signs agree

In the first row, the certified unit \(\eta\) and the candidate unit \(\rho\) both have signs \((-,-,+)\) at \(971,60213323875189,967\). The unit group of norm one is \(\{\pm\epsilon^j:j\in\mathbb Z\}\) for the least positive real unit \(\epsilon>1\). The nonconstant signs require odd exponents for both units, and the equal signs require the same scalar sign. Hence \(\rho/\eta\) is a square of a norm-one unit.

At an odd test prime \(p\nmid D\), the group of norm-one pairs modulo \(p\) is cyclic of order \(N_p=p-(D/p)\). In the split case it is isomorphic to \(\mathbb F_p^\times\); otherwise it is the kernel of the norm on \(\mathbb F_{p^2}^\times\). Its subgroup of squares has order \(N_p/2\). The image of the squares of the global norm-one units in the product over any test primes is itself cyclic. Its order therefore divides \(\operatorname{lcm}_p(N_p/2)\).

At the 18 primes in the [certificate](changing-n9-certificate.json), this least common multiple is 360360. Replaying the 41 contributing convergents modulo the test primes gives the reductions of \(\eta\). The least common multiple of the actual local orders of \(\eta^2\) is also 360360. Thus \(\eta^2\) generates the entire simultaneous image of the squares of global units. Every possible \(\rho\) must reduce to \(\eta(\eta^2)^j\) for one common \(j\bmod360360\). At each prime its constant coefficient gives \(x\) by \(971x+486=485\,\mathrm{const}(\rho)\). Requiring the three original square-class equations at all 18 primes eliminates every \(j\). [Finite-group replay](cyclic-unit-classes.mjs)

## The remaining eleven classes

The [common verifier](changing-fiber-verify.mjs) uses \(D=971d_3,\ U=971x+486,\ K=485\) except on the four classes with \(d_1=(c-1)/971\), where \(D=c(c-1),\ U=971cx+(971+c)/2,\ K=(c-971)/2\). The [balanced Pell enumerator](../projective-grids/balanced-pell-orbits.mjs) factors these norm parameters using exact integers, including \(K=175401412448425072\).

In the short cubic model with \(P=bc,\ S=b+c+bc,\ X=9Px+3S,\ Y=27Py\), one gets \(0<-4A^3-27B^2<10^{123}\) and \(|A|<10^{43}\). The constants of [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2) satisfy \(c_1<10^{73}, c_2<10^{92}\), giving \(\log\max(|X|,|Y|)<10^{216}\). In each transform \(2U<X\), so the positive Pell indices are below \(10^{216}\).

There are 37 sequences on the eleven classes. The index sieve modulo 720720 eliminates 29. On the remaining eight, 102 lifts keep only the initial signed representatives among \(0,\pm1\). Their 6,248 prime tests give a 232-digit index modulus. Evaluating the surviving nonnegative indices gives the four positive inputs and \(x=0,y=1\).

~~~sh
node complete-changing-n9.mjs
~~~
