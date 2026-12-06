# Seven complete positive-input lists in the \(h=5\) resonant family

On each curve in the table, the four listed positive integers are all the solutions of \((1+ax)(1+bx)(1+cx)=y^2\) with positive integral \(x\).

| \(T\) | \((a,b,c)\) | Every positive input \(x\) | Local square classes | Continued-fraction steps |
|---:|---|---|---:|---:|
| 676 | 18279, 105287, 440258387837182364404061129051654 | 25, 57190037456666268081120, 228760193281249012036056, 6339719580581645357237787080064332880 | 144 | 3,929,968 |
| 1301 | 67704, 389975, 306914566634519381595328355834152079 | 25, 2906072153495559889309920, 11624289210137811834608856, 4419569532877966952725916318372469697680 | 64 | 248,211 |
| 3699 | 547304, 3152471, 10594710604806960322230575516607159255679 | 25, 1535144927746785240619319520, 6140579749944388792816266456, 152563831741320247860628495588443436121819280 | 6 | 99,670 |
| 4324 | 747879, 4307783, 50478063473208337438058355170469896757254 | 25, 3917035750497013663296330720, 15668143074731472712090333656, 726884110639452036246206178252421160625894480 | 48 | 3,883,259 |
| 4949 | 979704, 5643095, 194724412068262894151340294917982537784079 | 25, 8805381271727685826654621920, 35221525211741266470602480856, 2804031523845065026236364869395037382131649680 | 48 | 372,092 |
| 5574 | 1242779, 7158407, 639610416281525673610387070814277131936154 | 25, 17974020886606606958726193120, 71896083747298167863680708056, 9210389968720898223553281136991632425503084880 | 432 | 18,596,256 |
| 6301 | 1588104, 9147479, 2179418820950858526954733687356255365064479 | 25, 37505964999352104016329220320, 150023860325419794753162071256, 31383630953075357159356663164134961720061096080 | 4 | 764,180 |

The parameter equations are \(25a=T^2-1\) and \(25b=144a-1\). With \(g=120\), the index \(j=-3\) in the prescribed-height construction produces \(c\), the fixed input \(25\), the two adjacent inputs and the regular input. The verifier reconstructs these integers. For each compatible square class of the three factors it enumerates the binary norms up to \(x=10^{1000}\) using the continued fraction of each congruence line for the first two factors. It checks candidates against all three square classes. The complete four-input list at these heights is recorded separately for each fiber. The exact prime factorizations in the descent use deterministic Miller–Rabin for inputs below \(2^{64}\) and complete \(n-1\) certificates for larger primes. Pollard's method supplies divisors. A failed factor search stops the verifier.

## Passing from the finite search to all heights

Set \(p=(b-a)c,\ q=b(c-a),\ Z=abcx+bc\) and \(E:Y^2=Z(Z-p)(Z-q)\). The full local two-descent gives \(\mathrm{rank}\,E(\mathbb Q)\le3\) for each specific curve. The finite-field tests exhibit three marked points independent modulo three, including a good reduction with order prime to three. These prove rank three. Two good reductions with orders of greatest common divisor four, excluding each other's residue characteristic, bound rational torsion by four. All four rational two-torsion points are present.

Write \(\Delta_0=16p^2q^2(q-p)^2\) and \(U=(1+pq)^2+4(1+p)(1+q)\). For these seven curves \(\Delta_0<10^{300}\), \(U<10^{200}\), \(q<10^{50}\) and \(q/(q-p)<6\). Their discriminant valuation at 2 is either 10 or 16, ensuring bad reduction and conductor at least two. The Szpiro ratio is below \(300\log(10)/\log(2)<1000\). Petsche's Theorem 2 gives
\[
\widehat h(P)\ge\frac{\log2}{10^{15}\,1000^6\,\log^2(104613\cdot1000^2)}>10^{-36}
\]
for every nontorsion point. The duplication estimate gives \(\widehat h(P)<h(Z(P))/2+77\). The three chosen generators \(G_i\) have integral coordinates \(Z(G_i)<10^{86}\), so each has height below 200. [Petsche, Theorem 2](https://nyjm.albany.edu/j/2006/12-16p.pdf#page=3)

Take \(\mu=10^{-36}\). The volume comparison in the preceding finite-index proof gives subgroup index \(b_0\le(1+6\sqrt{200/\mu})^3<10^{60}\), determinant of its canonical Gram matrix exceeding \(\mu^3/16\), and smallest eigenvalue greater than \(10^{-115}\) since its trace is below 600. Thus for \(b_0P=\sum_i w_iG_i+D\), with \(D\) two-torsion and \(M=\max_i|w_i|\),
\[
 10^{-237}M^2<\widehat h(P)<\tfrac12\log Z+77 .
\]
We use \(b_0<10^{62}\) for logarithm estimates. The rational torsion points represent no positive input. [Finite-index comparison and normalization](TwoFurtherFibers.md)

Suppose \(x>10^{1000}\). With \(q<10^{50}\), the cleared short equation coefficients and the \(j\)-invariant have logarithmic height below 750, including the fixed normalization factors in the appendix of Stroeker and Tzanakis. In particular the numerator and denominator of \(j=256(p^2-pq+q^2)^3/[p^2q^2(q-p)^2]\) are smaller than \(256(3q^2)^3\). All three doubles \(2G_i\) have canonical height below 800, and the period-area term is bounded by \(3\pi 6^{1/4}\). The same explicit David estimate applies with \(r=3,\ \mathcal E=e,\ A_i=1000,\ c_4<10^{120}\). For \(M\ge10^{550}\), \(B=4M\) exceeds \(e^{1000}\), and \(\log\log B+751<\log M\). Taking logarithms of the nonzero linear form \(4b_0R_F(Z,Z-p,Z-q)\) gives
\[
 10^{-237}M^2-250
 <10^{120}(\log B+1)(\log\log B+751)^5
 <2\cdot10^{120}M^{0.6}.
\]
Here \(\log(4\sqrt 2\,10^{62})+77<250\), since \(Z>2q\). Thus \(M<10^{550}\). [Stroeker and Tzanakis, explicit elliptic logarithm bound](https://users.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf#page=19)

The seven outward-rounded Carlson calculations verify the real period \(\omega>10^{-27}\). The first exact distance reduction uses \(H=10^{550},C=10^{2225}\) and gives \(Z<10^{3529}\). Then \(M^2<10^{237}(3529\log(10)/2+77)<10^{241}\). The reduction with \(H=10^{123},C=10^{510}\) gives \(Z<10^{953}\), contradicting \(x>10^{1000}\). Both reductions certify every leading Gram determinant greater than \(19H^2\) times its predecessor and verify unimodularity of the integer basis change. The receipts retain all 2,310-decimal-place enclosing endpoints, rounded integers and transformations.

The standalone replay reads and verifies both receipts from this directory.

```sh
node verify-h5-seven.mjs
```

The W122 team developed the prescribed-height construction, binary norm machinery, finite reduction routines and real logarithm verifier. W100 derived the finite-index argument and verified the seven specializations above.
