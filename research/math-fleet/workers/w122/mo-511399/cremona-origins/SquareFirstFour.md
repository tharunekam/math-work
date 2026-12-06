# Four complete curves from the square-first search

Each row lists every positive integer \(x\) for which \((1+x)(1+bx)(1+cx)\) is a square. The four positive witnesses on each curve were already known from finite searches. The certificate bounds every possible input independently of any Mordell–Weil basis.

| Coefficients \((1,b,c)\) | All positive inputs | Square classes | Pell sequences | Lift prime tests |
|---|---|---:|---:|---:|
| \((1,2,542089)\) | 3, 80, 3363, 271043 | 8 | 8 | 1,963 |
| \((1,8,24641)\) | 1, 528, 3079, 17955 | 8 | 11 | 1,630 |
| \((1,15,1162)\) | 2, 24, 846, 1520 | 4 | 10 | 2,583 |
| \((1,18,83215)\) | 17, 168, 440, 4622 | 8 | 20 | 3,110 |

On \((1,2,542089)\), the first three inputs have \(x+1=2^2,9^2,58^2\). The regular mark is \(271043\). The respective positive square roots of the whole product are \(6748,\ 752031,\ 203112868,\ 146929428828\). For the three inputs 3, 80, 3363, the [reverse calculation](../square-first-coefficients/CoefficientThree.md) also determines every positive third coefficient when the first two coefficients are 1 and 2. They are 2 and 542089. Two other curves in the table are also [earlier four-point sources](../b6-vieta/positive-chart-sources.json).

## Square classes, heights, and the finite certificate

Use \(1+a_i x=d_i y_i^2\) with positive squarefree \(d_i\). A prime in \(d_i\) divides the difference between \(a_i\) and some other coefficient. Enumerate all such square classes, require \(d_3=d_1d_2/\gcd(d_1,d_2)^2\), and test common local residues as in the [second changing curve](ChangingN2.md). With \(\ell=\gcd(2,b+1)\), set
\[
 U=(2b x+b+1)/\ell,\quad D=b\,d_3,\quad K=(b-1)/\ell,\quad
 V=(2/\ell)\sqrt{(1+x)(1+bx)/d_3}.
\]
Then \(U^2-DV^2=K^2\). In the single split class on \((1,8,24641)\), enumerate divisor pairs in \(K^2=(U-\sqrt D\,V)(U+\sqrt D\,V)\). For the other classes use the [generalized Pell enumerator](../projective-grids/balanced-pell-orbits.mjs). It finds all reduced seeds in \([K,K\epsilon)\), where \(\epsilon\) is the chosen norm-one unit. The first row has \(K=1\), giving only the principal seed on each class.

For \(S=b+c+bc,\ T=bc+(b+c)bc,\ X=9bcx+3S,\ Y=27bcy\), the short equation has \(A=81T-27S^2,\ B=729(bc)^2-243ST+54S^3\). On all four curves \(0<-4A^3-27B^2<6\cdot10^{40}\) and \(|A|<10^{14}\). Thus \(c_1<10^{29}\) and \(c_2<10^{35}\) in [Hajdu and Herendi, Theorem 1](https://math.unideb.hu/sites/default/files/inline-files/ellracuj.pdf#page=2). The bound \(5\cdot10^{64}c_1\log(c_1)(c_1+\log c_2)<10^{126}\), together with \(U+V\sqrt D\le2U<X\) and \(\epsilon>e\), bounds each nonnegative Pell index by \(10^{126}\).

For all 49 sequences, test the admissible residues of \(U\) and the periods of the seed pairs modulo the listed moduli. At index modulus 720720 only 18 sequences survive, with signed representatives of absolute value at most seven. On each survivor 68 lifts retain only the original representatives. The resulting 142-digit modulus forces every nonnegative index to equal a retained representative. Direct evaluation gives the table and the control \(x=0,y=1\) on each curve. The larger local test moduli cut out two extra base residues on each of the first two curves.

~~~sh
node complete-square-first-four.mjs
~~~

[Four certificates](square-first-four-certificates.json) · [Shared verifier](changing-fiber-verify.mjs)
