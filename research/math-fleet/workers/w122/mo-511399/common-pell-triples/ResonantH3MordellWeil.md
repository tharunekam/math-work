# The entire Mordell–Weil group of the h = 3 resonant curve

For \(K=\mathbb Q(T)\) and \(h=3\), the full Mordell–Weil group of \(y^2=(1+Ax)(1+Ex)(1+Cx)\) is
\[
 E(K)=\mathbb Z P_0\ \oplus\ \mathbb Z P_H\ \oplus\ \mathbb Z L\ \oplus\ E[2],
 \qquad E[2]\cong(\mathbb Z/2)^2 .
\]
Here \(P_0=(0,1)\), \(P_H\) has abscissa \(H=9\) and the signed ordinate in ResonantSquareHeight.md, and \(L\) is the rational half \(2L=U+P_0\) constructed in ResonantMarkedGroup.md. In particular there is no additional independent rational function-field section. The rank may increase on a specialized fiber.

## Kummer upper bound

Put \(s=4T,\ z=4s^2-208,\ a=s^2-16,\ e=s^2-25,\ c=(z+135)(z^2+135z+3888)\). Then \(A=a/144,\ E=e/81,\ C=c/648^2\). After the fixed-square scaling of \(AECx\) by \(23328^2\), the integral monic cubic has roots
\[
 r_1=-46656ae,\qquad r_2=-9ac,\qquad r_3=-16ec .
\]
Let \(d_i=X-r_i\bmod K^{*2}\) be the usual split two-descent coordinates. Their product is a square and the kernel is \(2E(K)\). At the root \(X=r_i\) use \(d_i=(r_i-r_j)(r_i-r_l)\) and the ordinary differences for the other two entries; at infinity the three squareclasses are trivial. The kernel criterion follows from the rational halving formula for a split cubic (also used in ResonantMarkedGroup.md).

The ten primitive horizontal factors are listed in bit order. The last column is the order of the indicated root difference at that irreducible place.

| Bit | Polynomial | Colliding pair | Order |
|---:|---|---|---:|
| 0,1 | \(s-4,s+4\) | 1,2 | 2 |
| 2,3 | \(4s^2-181,4s^2-109\) | 1,2 | 1 |
| 4,5 | \(s-5,s+5\) | 1,3 | 2 |
| 6 | \(2s^4-127s^2+1682\) | 1,3 | 1 |
| 7 | \(4s^2-73\) | 2,3 | 1 |
| 8 | \(4s^4-281s^2+4768\) | 2,3 | 1 |
| 9 | \(7s^2-256\) | 2,3 | 1 |

The verifier checks each factorization exactly. The four quadratics have nonsquare root discriminants. Irreducibility of bit 6 follows from ResonantH3PolynomialSections.md. For bit 8 the two possible \(s^2=(281\pm9\sqrt{33})/8\) have norm \(1192\), which is not a rational square. Neither can be a square in the quadratic field, proving the quartic irreducible.

Away from these factors the \(r_i\) are integral with distinct residues. A pole of \(X\) has even order from the cubic equation; at an integral \(X\) at most one difference can vanish, hence its order is even. At a collision one bit \(b_j\) records the common valuation parity of the two colliding coordinates; the third has even order. Each \(d_i\) can therefore be represented by a rational constant \(c_i\) times the product of the factors belonging to its pairs and selected by those ten bits. The constants satisfy \(c_3=c_1c_2\bmod\mathbb Q^{*2}\).

Only primes 2 and 3 and the sign can occur in the constants. For any \(p\ge5\) the three polynomial roots have distinct residues as elements of \(\mathbb F_p(s)\): the differences involving \(r_1\) have nonzero leading coefficient there, and \(r_2-r_3=c(7s^2-256)\) remains nonzero even at 7. The preceding parity argument applies to the vertical Gauss valuation, and each primitive horizontal polynomial has vertical valuation zero. The relevant squareclasses are thus parametrized by 16 bits, the last six giving \((-1,2,3)\) for \(c_1\) then \(c_2\).

At infinity the roots scaled by \(s^{-8}\) are integral with distinct residues, and the scaling is a square. Thus the degree of each coordinate's polynomial product is even. The first two independent parity rows have masks 51 and 3.

At a simple collision of \(r_i,r_k\) modulo \(f\), let \(l\) be the remaining index. Writing bars for residue squareclasses, the unit representative of the third class satisfies
\[
                 \overline{d_l}=\overline{(r_i-r_l)}^{b_f}.
\]
If \(X\) tends to the colliding root, the minimum of its two positive contact orders is one, hence their common parity is odd and the third specializes to \(r_i-r_l\). Away from that root the first two differences have equal unit residues (also after normalizing a pole). Their product is a square in the residue field, forcing the third unit class to be square. The same claim holds at the other distinct root using the product of its two nonvanishing differences. At the double places the value of \(r_i-r_l\) is a square: for \(A=0\) one has \(C=E\), and for \(E=0\) one has \(C=A\), with the fixed scaling a square. Thus the displayed constraint still holds for even or odd contact order.

Each finite row below applies this necessary squareclass equality to a simple root of \(f\) modulo the indicated prime, avoiding every other collision. A simple root lifts to \(\mathbb Q_p\); the unit values of all other factors can then be tested by their Legendre symbols. No claim about reducing an arbitrary rational point with integral coordinates at that parameter is needed.

| Row | \((p,s,\mathrm{bit})\) | Binary row mask as an integer |
|---:|---|---:|
| 1,2 | Infinity, coordinates 1,2 | 51,3 |
| 3 | \((5,2,2)\) | 56244 |
| 4 | \((7,1,3)\) | 46712 |
| 5 | \((7,2,5)\) | 41871 |
| 6 | \((7,3,1)\) | 46736 |
| 7 | \((11,2,2)\) | 27760 |
| 8 | \((11,4,0)\) | 28368 |
| 9 | \((11,5,4)\) | 25100 |
| 10 | \((13,5,4)\) | 16384 |
| 11 | \((17,4,0)\) | 36864 |

These rows have binary rank 11. Hence \(\dim_{\mathbb F_2} E(K)/2E(K)\le5\). The curve is nonisotrivial and has full rational two-torsion. The free rank is therefore at most three by the function-field Mordell–Weil theorem, and the three known independent sections give equality.

## Height determinant and the index

Work geometrically over \(\mathbb C(s)\) to compute the heights. The model has four fibers of type \(I_4\) at the four linear places of order two, and sixteen \(I_2\) fibers at the remaining simple complex roots. There are no triple collisions. Infinity is good after scaling \(X,Y\) by \(s^{-8},s^{-12}\). The minimal discriminant degree is \(4\cdot4+16\cdot2=48\), so \(\chi=4\). The surface height is
\[
 \langle P,P\rangle=2\chi+2(P\cdot O)-\sum_v\mathrm{contr}_v(P).
\]
For \(I_m\), contact with component \(k\) contributes \(k(m-k)/m\). The mixed pairing denominator also divides \(m\). Thus four times the pairing of any two sections is integral. [Schütt and Shioda, *Elliptic surfaces*, §11.8 and Table 4](https://arxiv.org/pdf/0907.0298#page=51)

At a nodal \(I_2\) specialization the correction is \(1/2\). For an \(I_4\) specialization a contact of order one with the colliding pair gives components \(1,3\), and contact of order at least two with both roots gives component 2. Indeed, over the completed local ring the difference of the local square and the square of the centered \(X\)-coordinate factors into two parameters whose product is the square of half the root difference. Their two orders sum to four. A contact of order one gives orders \(1,3\); if both centered factors have order at least two, their orders are \(2,2\).

For \(P_0,P_H,V,U\) the scaled monic \(X\)-coordinates are respectively
\[
 0,\quad aec,\quad aec\,z/81,\quad
 aec(z+54)(z+72)(z+126)/6561.
\]
Thus the intersection numbers with \(O\) are \(0,1,2,4\), respectively, by the pole orders in the good infinity model. At every zero of \(C\) all four hit the \(I_2\) node. None hit the other simple collision nodes. The verifier checks exactly the divisibilities of each displayed numerator-minus-root over \(\mathbb Q[s]\), including the quadratic and quartic places. At \(A=0\) the fixed section \(P_H\) meets component 2; in all other cases at \(A=0,E=0\) the contact is with component 1 or 3.

| Section | \(P\cdot O\) | Height |
|---|---:|---:|
| \(P_0\) | 0 | 2 |
| \(P_H\) | 1 | \(7/2\) |
| \(V\) | 2 | 6 |
| \(U\) | 4 | 10 |

Using \(V=U+2P_0\) gives \(\langle U,P_0\rangle=-3\). The involution \(T\mapsto -T\) fixes \(P_0,U\) and negates \(P_H\) (its ordinate is \(T\) times a rational function of \(T^2\)), so both cross pairings with \(P_H\) vanish. Using \(2L=U+P_0\) gives
\[
 4\,\mathrm{Gram}(P_0,P_H,L)=
 \begin{pmatrix}8&0&-2\\0&14&0\\-2&0&6\end{pmatrix},\qquad
 \det=616=2^3\cdot7\cdot11 .
\]
The square of the index of these three generators in the complete free lattice divides 616, since the scaled full Gram matrix is integral. No odd prime can divide the index. An even index is excluded by the 2-saturation certificate at the good specialization \(T=19\) in ResonantMarkedGroup.md. A generic divisibility by two in a nonzero binary word in the three generators and two torsion generators would specialize to that same divisibility on the good fiber. The existing finite-field certificate explicitly excludes all 31 words.

Finally rational torsion specializes injectively on this good characteristic-zero fiber. The orders at its good reductions modulo 11 and 13 are 12 and 20. The prime-to-residue-characteristic torsion reduction theorem at these two distinct primes therefore bounds the rational torsion by four, all supplied by \(E[2]\). This proves the claimed generators and all claims about the group.

The accompanying verify-resonant-h3-mordell-weil.cjs recomputes the polynomial factorizations, all relevant contact orders, finite-field character rows, binary rank, Gram determinant and torsion point counts. W122 supplied the marked Pell construction. W100 derived the resonant family, its halving relations, and this complete two-descent and lattice calculation. W122 independently audited the local constraints, heights and index deduction.
