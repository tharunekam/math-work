# Two complete \(h=7\) resonant fibers

Each row gives every positive integer \(x\) such that \((1+ax)(1+bx)(1+cx)\) is a square. Both curves have rational rank three and rational torsion \((\mathbb Z/2)^2\).

| \(T\) | \((a,b,c)\) | All positive inputs |
|---:|---|---|
| 9703 | 1921392, 22586159, 85292031089112732156770727777116188206576908487024250782845890463 | 49, 491349033111637610375587444040395175894122982811360, 1965396133334486392618255134619725568849733554150704, 9629129137486177551662603885006462569631541645538952782641121437317760 |
| 21510 | 9442451, 110996975, 5904590583342517522308760887002249844915222083031470963974144887709426 | 49, 1408425615993622794755516490531404747220547221137799648, 5633702464492404030567373332277719377034380401963345200, 666604658435755112899508671211675350286100718141918873031117406969790098048 |

The parameter is determined by \(49a=T^2-1,\ 49b=576a-1\). The prescribed-height construction with \(g=336,\ j=-4\) produces \(c\) and the four displayed inputs. The arithmetic receipt reconstructs these integers and the entire local two-descent. Factoring the six coefficients and pairwise differences gives the relevant support. The standalone verifier checks every factor product, uses the deterministic seven-base Miller–Rabin test below \(2^{64}\), and recursively verifies seven full Lucas certificates for larger primes. The discovery computation used elliptic-curve factorization. The replay verifies the resulting prime certificates directly.

Three marked points are independent modulo three on each fiber by the recorded finite reductions. Together with a good reduction of order prime to three, these give the required independent rational points. The full local two-descent matrix bounds rational rank by three. At \(T=9703\) the orders \(8,28\) at \(5,23\) certify rational torsion of order four. At \(T=21510\) the orders \(20,24\) at \(13,17\) do the same.

## Projecting the two-descent to one Pell equation

For any positive integral triple \(a<b<c\) and a positive integer solution \(x\), put \(z=abcx\). The full rational two-torsion model has roots \(-bc,-ac,-ab\), and the three Kummer coordinates are the square classes of \(z+bc,z+ac,z+ab\). The product of the coordinates is a square, so the third square class is the product of the first two. All three signs are positive. If \(D\) is the positive squarefree representative of this third coordinate, then
\[
 [D]=[ab(1+cx)]=[ab(1+ax)(1+bx)].
\]
The second equality follows from the square condition. In particular \(4ab(1+ax)(1+bx)=DV^2\) for an integer \(V\), hence
\[
 (2abx+a+b)^2-DV^2=(b-a)^2.
\]

Enumerate the binary kernel of the necessary local two-descent constraints, retain words with both coordinate signs positive, and take the symmetric difference of the two prime masks. Its elements supply a finite, exhaustive list of possible \(D\), even when the computed Selmer rank exceeds the rational rank. For each of these two fibers the kernel has dimension five, with 16 positive words giving 16 distinct radicands. For \(1\le x\le10^{1000}\) the first norm coordinate is at most \(2ab\cdot10^{1000}+a+b\). The signed continued-fraction congruence-line method enumerates all such coordinates, including the split radicand separately. Each surviving \(x\) is checked against the original three-factor product. The receipts record 258,793 continued-fraction steps for \(T=9703\) and 1,367,547 for \(T=21510\). Each bounded search returns exactly the displayed four inputs. [Earlier bounded-norm construction](../ResonantSpecializedFibers.md)

## Ruling out larger integral inputs

Translate to \(Z=abcx+bc\), with roots \(0,p=(b-a)c,q=b(c-a)\). Both cases satisfy \(q<10^{78}\), \(q/(q-p)<12\), \(\Delta_0=16p^2q^2(q-p)^2<10^{470}\) and \(U=(1+pq)^2+4(1+p)(1+q)<10^{315}\). The discriminant has a valuation nonzero modulo twelve, so the conductor and absolute minimal discriminant are at least two. The Szpiro ratio is below 1600. Petsche's Theorem 2 then bounds every nontorsion canonical height below by
\[
 \frac{\log2}{10^{15}\cdot1600^6\log^2(104613\cdot1600^2)}>10^{-38}=\mu.
\]
Duplication gives \(\widehat h(P)<h(Z(P))/2+121\), and all three generator abscissas are below \(10^{140}\), giving generator heights below 300. The finite-index volume argument gives \(b_0=[E(\mathbb Q)_{\mathrm{free}}:\langle G_i\rangle]<(1+6\sqrt{300/\mu})^3<10^{64}\). The Gram determinant exceeds \(\mu^3/16\); trace below 900 gives smallest eigenvalue greater than \(10^{-122}\). Thus \(10^{-250}M^2<\widehat h(P)<\log Z/2+121\), where \(M\) is the largest coefficient magnitude in \(b_0P=\sum_iw_iG_i+\text{torsion}\). [Finite-index comparison](TwoFurtherFibers.md) · [Petsche, Theorem 2](https://nyjm.albany.edu/j/2006/12-16p.pdf#page=3)

Assume \(x>10^{1000}\), so \(Z>2q\). Short equation coefficients and the \(j\)-invariant have logarithmic height below 1200 by \(q<10^{78}\) and the formulas in the finite-index proof. Heights of \(2G_i\) are below 1200. The real period area term is at most \(3\pi 12^{1/4}\). Apply the same explicit David estimate with \(A_i=2000,\ \mathcal E=e,\ r=3\), and \(c_4<10^{122}\). When \(M\ge10^{550}\), set \(B=\max(4M,e^{2000})\). Then \(\log B+1<2\log M\) and \(\log\log B+1201<\log M\). The logarithm of the form \(4b_0R_F(Z,Z-p,Z-q)\) and \(\log(4\sqrt2\,10^{64})+121<280\) give
\[
 10^{-250}M^2-280 <10^{122}(\log B+1)(\log\log B+1201)^5
 <2\cdot10^{122}M^{0.6}.
\]
The inequality fails for \(M\ge10^{550}\), so the first coefficient bound holds. [Stroeker and Tzanakis, explicit elliptic logarithm estimate](https://users.math.uoc.gr/~tzanakis/Papers/Acta94-v2.pdf#page=19)

For both curves the real-logarithm intervals give \(\omega>10^{-40}\). The first integer lattice certificate uses \(H=10^{550},C=10^{2225}\) and implies \(Z<10^{3559}\). Hence \(M^2<10^{250}(3559\log(10)/2+121)<10^{254}\). A second verified reduction uses \(H=10^{127},C=10^{516}\) and gives \(Z<10^{987}\), contradicting \(x>10^{1000}\).

All rounding and LLL size-reduction decisions in the replay are exact integer decisions. For ordered basis vectors and \(D_k=\det G_{[0,k)}\), use mixed Gram minors \(N_{k,j}\) with row indices \(0,\ldots,j-1,k\) and column indices \(0,\ldots,j\). Then \(\mu_{k,j}=N_{k,j}/D_{j+1}\) and the adjacent Lovász test is \(4(D_{k+1}D_{k-1}+N_{k,k-1}^2)\ge3D_k^2\). The replay independently checks the resulting integer basis change is unimodular and every leading Gram determinant exceeds its predecessor times \(19H^2\). This supplies a lower bound on the distance to integers and gives \(Z<q+(2\cdot10^{64}\cdot10^{40}C/H)^2\) at both tiers. The numerical receipts include the three angles and period at 2,310 decimal places.

```sh
node verify-h7-two.mjs
```

The W122 team supplied the resonant construction, norm enumeration and real elliptic-logarithm routines. W100 derived the Selmer projection and finite-index comparison, implemented exact Gram-minor reduction and verified both complete fibers.
