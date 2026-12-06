# All rational charts on the twenty rank-three split Cremona curves

Exactly 22 primitive positive coefficient triples with a positive integral input occur anywhere on the twenty rank-three full-rational-two-torsion curves below conductor 500,000. Nineteen have one input. The other three are as follows.

| Coefficients | All positive inputs | Square roots |
|---|---|---|
| \(1,10,41\) | \(3,44,168\) | \(124,5985,44239\) |
| \(4,17,65\) | \(3,15\) | \(364,3904\) |
| \(12,37,337\) | \(2,1344\) | \(1125,19060033\) |

In particular none of these elliptic curves realizes even four positive integral inputs on a single chart. All nineteen singleton triples, inputs and roots are in the adjoining per-curve receipt. A nonprimitive triple arises by multiplying a primitive triple by a divisor of its positive input and dividing the input by that divisor. This determines the complete lists on those triples as well.

The fifty pinned allgens files give twenty such curves, each in a different rational isogeny class, and supply a full basis for its free group and torsion. Their torsion is exactly of type \((2,2)\). Every isomorphism class meeting the assumptions occurs in the enumeration. Other curves in the same isogeny class can only represent three distinct positive slopes if they also split, and would then be among these same twenty. This extends the [earlier radius-five work](../cremona-generators/Cremona.md) to every rational point and chart. [Cremona generators](https://github.com/JohnCremona/ecdata/tree/6fedd3ab463a70e52061ebc0b04832ad19fd2e01/allgens) · [Reviewed database reliability](https://www.lmfdb.org/knowledge/show/rcs.rigor.ec.q)

## Whole-group bounds

We use the argument for [the complete class 21840f](AllOrigins21840f.md) on each source. Multiply the minimal abscissa by four and subtract its least branch root to obtain \(Z\) on \(Y^2=Z(Z-p)(Z-q)\), with positive integers \(p<q<5000\). Put \(g=\gcd(p,q)\). A chart imposes the denominator bound on \(Z/g\) with coprime gaps \(p/g,q/g\). It follows that \(Z>2q\) and \(h_Z<2\log Z\), since \(h_Z\le h_{Z/g}+\log g\). The positive leading coefficients force the increasing real chart. All branch poles and signs are covered by rational two-torsion and negation.

For each model both homogeneous duplication quartics have coefficient sum below \(10^{18}\). The two Sylvester cofactors bound \(h_Z(2P)-4h_Z(P)\) between \(-308\) and \(42\), exactly as for 21840f. Hence \(\widehat h(P)<\log Z+7\). Six doublings from each of the three generators and their three pairwise sums, with the corresponding tail \([-308,42]/(6\cdot4^6)\), give rational interval enclosures for all six entries of the canonical Gram matrix. Entries are rounded outward to multiples of \(1/1000\). For a test eigenvalue, the determinant and leading principal minors are positive at all 64 vertices of this symmetric interval box. Positive definiteness on its convex hull proves the same lower bound for the true matrix. Every per-model lower bound is at least \(0.32\). Thus \(0.32M^2<\log Z+7\) for \(M=\max|m_i|\).

For the real elliptic logarithms the short coefficients satisfy \(h(a/4,b/16)<100\), by translating the roots of magnitude below 5000 to zero sum. The reduced numerator and denominator of \(j=256(p^2-pq+q^2)^3/(p^2q^2(q-p)^2)\) have magnitude below \(10^{40}\). The period area term is at most \(3\pi(q/(q-p))^{1/4}<30\pi\), by taking one arithmetic-geometric mean step in the denominator before bounding the ratio of the real to imaginary period. The heights of the three doubles are less than 200, also directly bounded from generator coordinates by one-step height comparison. Hence in the Stroeker–Tzanakis appendix use \(r=3,\ A_i=200,\ \mathcal E=e,\ t=1\), and \(c_4<10^{150}\). The form in the three doubled generators and the real period has absolute value \(4\ell(P)<4\sqrt{2/Z}\), with integer coefficients bounded by \(4M\) when \(M\ge1\). At \(M\ge10^{180}\), David's theorem with \(B=4M\) bounds \(0.16M^2\) by \(10^{150}(\log(4M)+1)(\log\log(4M)+101)^5+6\). Both logarithmic factors are bounded respectively by \(2\log M\) and \(\log M\), and \(\log M<M^{1/10}\), a contradiction. [Explicit David bound](https://www.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf)

For every curve the rigorous Carlson intervals have precision 775 decimal places and prove \(\omega>1/100\) in these coordinates. To reuse the exact three-product interval routine, take \((u,y)=2G_1\) on the identity component. The three positive rationals \(|y|/(u-e_i)\) have pairwise products \(u-e_j\). Clear their denominators by \(L\) and use \(W=L^2(Z-u)\). The real period on \(Z\) is \(L\) times the computed period. All vertex checks and three exact Gram-determinant lower bounds per model are reproduced by the verifier.

The three pairs \((\log_{10}C,\log_{10}H)=(740,180),(18,3),(13,2)\) all give squared Gram–Schmidt lengths above \(19H^2\). As before this gives \(Z<q+40000(C/H)^2\). The first reduction gives \(M<1000\), the second \(M<100\), and the third \(M<16\). We therefore examine the entire coefficient cube \([-16,16]^3\) up to simultaneous negation on every curve.

## Exact point and chart checks

Before group addition, the signed logarithm of each doubled generator can be oriented by the sign of its ordinate, up to one common sign. At precision \(10^{-10}\), the distance of the corresponding integer combination to the nearest integer has an explicit lower bound after subtracting \(\sum|m_i|10^{-10}\) for rounding. A positive lower bound \(d\) gives \(Z\le q+(200/d)^2\) for all four torsion translates of this word. The interval Gram matrix supplies a lower bound on its canonical height. When these bounds contradict \(\widehat h(P)<\log Z+7\) the word is discarded. Every other one of the 4,284 words is added over the rationals and translated by all four torsion points. Exactly 251 coordinates meet the two original common-origin inequalities.

For coprime normalized roots \(0<p'<q'\), let \(N/D\) be one of those coordinates and \(k\) the first integer ratio. The positive integer \(E=N-p'Dk\) divides \(k(N-p'D)\), hence divides \(N(N-p'D)\). Factoring the two factors separately by exhaustive prime trial division and then checking every positive divisor covers all \(2\le k<N/(Dq')\). The search generated 87,559 divisors, 334 candidate quotients, 52 passing triples of integer ratios and 26 actual square inputs. Dividing the three ratios minus one by their gcd gives the primitive coefficient triple. Each square root is checked directly on the original product. The classifier also agrees with the unrestricted subset sieve through six on every terminal abscissa pool. [Independent divisor derivation](https://github.com/tharunekam/math-work/commit/5cf51ea0516dcc8b65b39dfb7631d9639105bc8b)

~~~sh
node verify-all-origins-rank-three.mjs path/to/ecdata
~~~
