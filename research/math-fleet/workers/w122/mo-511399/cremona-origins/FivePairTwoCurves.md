# Five complete curves with first coefficients 1 and 2

For each row, the positive integers listed are all those for which \((1+x)(1+2x)(1+cx)\) is a square. The [1,547-curve interval search](../square-first-coefficients/ArbitraryInputIntervals.md) found these marks and determined the inputs through \(10^{120}\). This certificate covers every remaining height.

| Third coefficient \(c\) | All positive inputs | Pell sequences | Lift prime tests |
|---:|---|---:|---:|
| 1217711 | 4, 220, 1104, 608854 | 16 | 3,127 |
| 57206531 | 4, 1512, 7564, 28603264 | 8 | 3,116 |
| 454734773 | 256, 655, 737, 227367385 | 24 | 3,105 |
| 712531 | 4, 12, 356264, 319786259687 | 32 | 3,119 |
| 27210751 | 24, 1064, 13605374, 3105744484 | 16 | 2,577 |

For each square class \((d_1,d_2,d_3)\) write \(1+x=d_1y_1^2\), \(1+2x=d_2y_2^2\), \(1+cx=d_3y_3^2\). The enumeration in the [four-curve proof](SquareFirstFour.md) gives 96 surviving square classes across the five curves. In each class \(U=4x+3\) solves \(U^2-2d_3V^2=1\), with \(V=2\sqrt{(1+x)(1+2x)/d_3}\). Each nonsquare field has the single principal seed \((1,0)\). All 96 fields in the table are nonsquare.

Use \(P=2c, S=2+3c, T=3+c\) and the integral short model in the [nine-curve proof](SquareFirstNine.md). Direct substitution gives \(0<\Delta<10^{59}\) and \(|A|<10^{20}\). In [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2), this gives \(c_1<10^{39},\ c_2<10^{46}\) and \(\log\max(|X|,|Y|)<10^{160}\). Since \(U+V\sqrt{2d_3}\le 2U<X\) and the fundamental unit exceeds \(e\), the Pell index is below \(10^{160}\).

The initial index modulus 720720 leaves 24 nonempty sequences. On each one 85 lifts retain the signed representatives of absolute value at most three and reach a 186-digit modulus. Across the curves the replay performs 15,044 lift-prime tests. Direct reconstruction yields the table and the control \(x=0,y=1\) on each curve.

~~~sh
node complete-five-pair-two.mjs
~~~

[Certificates](five-pair-two-certificates.json) · [Shared verifier](changing-fiber-verify.mjs)
