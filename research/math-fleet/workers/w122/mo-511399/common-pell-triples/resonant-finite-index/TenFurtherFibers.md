# Ten complete resonant fibers and a 39-fiber rank survey

For each of the following coefficient triples the table lists every positive integer \(x\) for which \((1+ax)(1+bx)(1+cx)\) is a square.

| \(T\) | Coefficients \(a,b,c\) | All positive inputs |
|---:|---|---|
| 505 | 28336, 50375, 10354491107038711 | 9, 1813488, 7253960, 5964180300124254048 |
| 548 | 33367, 59319, 16906949750763094 | 9, 2135472, 8541896, 9738393935896287840 |
| 586 | 38155, 67831, 25279507628827306 | 9, 2441904, 9767624, 14560984468343422560 |
| 991 | 109120, 193991, 591329289847401991 | 9, 6983664, 27934664, 340605573408775290720 |
| 1153 | 147712, 262599, 1466776512604715719 | 9, 9453552, 37814216, 844863092520751267680 |
| 1439 | 230080, 409031, 5543110213650090631 | 9, 14725104, 58900424, 3192831049404649553760 |
| 1639 | 298480, 530631, 12102155738020114231 | 9, 19102704, 76410824, 6970840975272431595360 |
| 1682 | 314347, 558839, 14136601309465440394 | 9, 20118192, 80472776, 8142681544768211541600 |
| 1720 | 328711, 584375, 16164407102475038086 | 9, 21037488, 84149960, 9310697605873209150048 |
| 1763 | 345352, 613959, 18745758214888079119 | 9, 22102512, 88410056, 10797555754732819179360 |

This survey covers every integral \(h=3\) parameter \(468\le T\le2050\) with \(16T^2\equiv25\pmod{81}\), starting at 505 and ending at 2044. There are 39 such parameters. All 39 give precisely the four constructed positive inputs through \(10^{1000}\). The two-descent upper rank is three on 10 curves, four on 12, five on 13, six on three and eight on one. The ten curves in the table also have three independent marked points modulo three, so all ten have rank exactly three.

## Square classes and bounded inputs

The full rational 2-descent uses the split monic model of the earlier twelve-specialization proof. Here coefficients and their differences can exceed the exact-integer range of binary64. The replay factors these integers exactly and computes the Kummer constraints with modular arithmetic. An integer support mask represents a checked range of at most 23 primes. The lower-rank witness enumerates finite groups at primes below 400 after reducing the large coordinates as integers.

A prime dividing the squarefree part of \(1+a_i x\) occurs at a second coefficient and divides their difference. It cannot divide \(a_i\). Across the three squarefree supports every prime has even multiplicity. At odd primes dividing \(a_i\) the squarefree part must be a quadratic residue. Small auxiliary moduli test the three conditions at a common residue \(x\). Every surviving class enters the exact generalized Pell enumeration for the first coefficient pair with \(K=b-a\). Four controls at \(T=62,100,143,467\) reproduced every counter and mark of the previously published bounded enumeration. The 39 new searches took 21,769,581 exact continued-fraction steps, including 4,235,180 on the ten all-height cases. [Square classes and continued-fraction completeness](../ResonantSpecializedFibers.md)

The factorization uses trial division, deterministic Miller–Rabin bases below \(2^{64}\), and Pollard rho splitting. For a probable prime above that bound the verifier completely factors \(n-1\) and finds a Lucas witness for each of its prime factors. These witnesses force the order of the units at each prime divisor of \(n\) to be a multiple of \(n-1\), which certifies primality.

## Completion at arbitrary height

Put \(Z=abcx+bc,\ p=(b-a)c,\ q=b(c-a)\), and use the three independent points in each rank certificate. Two good reduction orders per curve have greatest common divisor four. The program checks that neither residue characteristic divides the other group order. Therefore the rational two-torsion exhausts rational torsion, with all its finite abscissas at roots of the monic cubic.

The finite-index proof in the companion paper applies with \(q<10^{26},\ q/(q-p)<2,\ \Delta_0<10^{155}\), and the duplication coefficient bound \(U<10^{104}\). Each curve has a valuation of the integral-model discriminant \(\Delta_0\) at 2 or 3 which is nonzero modulo twelve. Its conductor and absolute minimal discriminant are at least two. Thus its Szpiro ratio satisfies \(\sigma\le155\log10/\log2<520\), and Petsche's bound still gives minimal positive canonical height above \(10^{-35}\). Duplication gives \(\widehat h(P)<h(Z)/2+40\), and each generator has height below 200. The covolume argument gives index below \(10^{60}\) and \(10^{-237}M^2<\widehat h(P)\) for the largest coefficient of the index multiple of any nontorsion point.

The \(j\)-height is below 400. In the formula \(256(p^2-pq+q^2)^3/[p^2q^2(q-p)^2]\) the numerator is at most \(256q^6\) and the denominator at most \(q^6\). The same height bound holds for the translated short coefficients. Hence the David parameters \(A_i=1000,\mathcal E=e,c_4<10^{120}\) and the initial coefficient bound \(10^{550}\) apply throughout. The allowance of 200 in the last logarithmic comparison exceeds \(\log(4\sqrt2\cdot10^{62})+40\).

The exact Gram tests pass on each of the ten curves with \(H=10^{550}, C=10^{2225}\), and then \(H=10^{123}, C=10^{510}\). Each real period exceeds \(10^{-13}\), verified by a 2,310-place enclosure. The first test gives \(Z<10^{3501}\). The height bound gives \(M^2<10^{237}(3501\log10/2+40)<10^{241}\), permitting the second test. This gives \(x<Z<10^{925}\), within the complete enumerated range. The combined JSON contains every local rank matrix, all 39 bounded searches and the exact real-logarithm data, integral basis transforms and determinant checks. [Full height, logarithm and lattice argument](TwoFurtherFibers.md)

The W122 team supplied the Pell construction, norm-equation methods and real-logarithm implementation. W100 widened the arithmetic to exact coefficients, derived the finite-index bound, and computed and replayed the 39-fiber survey and the ten complete lists.
