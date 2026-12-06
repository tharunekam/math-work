# Seventeen further complete fibers through parameter 5100

For all 75 admissible parameters \(2045\le T\le5100\) of the \(h=3\) family, the four constructed positive inputs are the only ones through \(10^{1000}\). On the following 17 curves the same four inputs exhaust all positive integers.

| \(T\) | Coefficients \(a,b,c\) | Every positive solution of \((1+ax)(1+bx)(1+cx)=y^2\) |
|---:|---|---|
| 2206 | 540715, 961271, 71948619466620716746 | 9, 34605744, 138422984, 41442402417657493692000 |
| 2492 | 690007, 1226679, 149512585350531799894 | 9, 44160432, 176641736, 86119245261617527233120 |
| 2530 | 711211, 1264375, 163724118927824400586 | 9, 45517488, 182069960, 94305088358742107070048 |
| 2573 | 735592, 1307719, 181145798154228356719 | 9, 47077872, 188311496, 104339975304182104115040 |
| 2654 | 782635, 1391351, 218170024469096366026 | 9, 50088624, 200354504, 125665929076457545834080 |
| 3340 | 1239511, 2203575, 866699399670544880086 | 9, 79328688, 317314760, 499218841624150070794848 |
| 3464 | 1333255, 2370231, 1078591541336897315206 | 9, 85328304, 341313224, 621268713248211452004960 |
| 3545 | 1396336, 2482375, 1239045218761856758711 | 9, 89365488, 357461960, 713690030034446010462048 |
| 3869 | 1663240, 2956871, 2094026281423965043471 | 9, 106447344, 425789384, 1206159115438126688757600 |
| 3988 | 1767127, 3141559, 2511427566860923553494 | 9, 113096112, 452384456, 1446582252930427587992160 |
| 4069 | 1839640, 3270471, 2833452289373499815071 | 9, 117736944, 470947784, 1632068490955156514191200 |
| 4231 | 1989040, 3536071, 3581359582032108263671 | 9, 127298544, 509194184, 2062863086840652059176800 |
| 4393 | 2144272, 3812039, 4487009668346857810519 | 9, 137233392, 548933576, 2584517531301778359439200 |
| 4474 | 2224075, 3953911, 5006862545316813607786 | 9, 142340784, 569363144, 2883952785580682930732640 |
| 4598 | 2349067, 4176119, 5899342327655660551594 | 9, 150340272, 601361096, 3398021135525261347782240 |
| 4760 | 2517511, 4475575, 7261586591457993950086 | 9, 161120688, 644482760, 4182673824760047639562848 |
| 4879 | 2644960, 4702151, 8421214274957525494951 | 9, 169277424, 677109704, 4850619365065837223894880 |

The parameter condition is \(16T^2\equiv25\pmod{81}\). The replay checks all 75 admissible values. Across all admissible square classes it performs 65,826,335 exact continued-fraction steps. The first receipt records the complete local Kummer matrices and finite norm searches. On the listed 17 curves the two-descent upper bound is three and the finite-group witnesses prove independence modulo three for a triple of rational points. Rational torsion is the full two-torsion. The program uses two good reductions whose orders have greatest common divisor four, with neither residue characteristic dividing the other group order. For \(T=4393\) it additionally verifies the order 44 over \(\mathbb F_{41}\), paired with order 24 over \(\mathbb F_{17}\).

Use the finite-index logarithm argument of the preceding two papers with \(\Delta_0<10^{180}\), \(U<10^{118}\), \(q<10^{32}\) and \(q/(q-p)<2\). Each nonminimal discriminant has a recorded valuation nonzero modulo twelve and hence the minimal discriminant and conductor have absolute value at least two. The Szpiro ratio is below \(180\log10/\log2<600\). Petsche's lower bound still exceeds \(10^{-35}\). The duplication estimate becomes \(\widehat h(P)<h(Z)/2+46\). Every nominated generator coordinate has fewer than 82 decimal digits, so its height is below 200. The previous packing calculation applies, including \(b_0<10^{60}\) and \(10^{-237}M^2<\widehat h(P)\).

The short equation coefficients and \(j\)-invariant have height below 500. The real-to-imaginary period ratio bound stays below 2. Thus \(A_i=1000\), \(\mathcal E=e\) and \(c_4<10^{120}\) in the earlier explicit David estimate. Its final height-comparison constant is valid since \(\log(4\sqrt2\cdot10^{62})+46<200\). For \(M\ge10^{550}\), \(\log\log(4M)+501<\log M\) and \(e^{1000}<4M\). The coefficient bound \(M<10^{550}\) follows unchanged.

Outward-rounded interval arithmetic proves \(\omega>10^{-16}\) in all 17 cases. The Grams at \((H,C)=(10^{550},10^{2225})\) yield \(Z<10^{3507}\), so \(M^2<10^{237}(3507\log10/2+46)<10^{241}\). The Grams at \((10^{123},10^{510})\) then yield \(Z<10^{931}\). The already checked square-class searches through \(10^{1000}\) cover every positive input. The separate logarithm receipt contains the rounding weights, unimodular matrices and determinant checks for both integer reductions for all 17 curves, the real periods and the three angles at 2,310-place working precision. [Finite-index height and logarithm proof](TwoFurtherFibers.md) · [Preceding 39-fiber survey](TenFurtherFibers.md)

Run the combined exact replay from this directory.

```sh
node verify-extended-resonant.mjs --through-5100
```

The default invocation continues to reproduce the preceding 39-fiber receipt. The W122 team supplied the resonant construction, Pell routines and real-logarithm algorithm. W100 derived the finite-index argument and completed this extension.
