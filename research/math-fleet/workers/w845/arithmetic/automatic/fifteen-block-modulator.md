# Fifteen blocks decide arbitrary one-row modulation

Fix a positive common multiple \(L\) of \(1,\ldots,9\). Choose nine arbitrary signed blocks, the block in row \(w\) having \(L/w\) signs and initial sign \(+1\). Repeat eight blocks periodically. Multiply successive copies of the ninth block by freely chosen signs \(u_0,u_1,\ldots\), starting with \(u_0=1\). Let \(P(X)\) be the product of the nine initial weighted blocks and decompose
\[
         P(X)=\sum_{s=0}^{L-1}X^s p_s(X^L),\qquad \deg p_s\le8.
\]
The degree bound follows from \(\deg P=9L-45\).

**Theorem.** The following are equivalent.

1. Some choice of the modulator makes the product ternary at every degree \(0,\ldots,15L-1\).
2. For every \(s\), \(p_s(z)=(1-z)^6 h_s(z)\), where \(h_s=h_0+h_1z+h_2z^2\) has integer coefficients with
   \[
                 |h_0|,\,|h_0+h_1|,\,|h_1+h_2|,\,|h_2|\le1 .
   \]
3. Repeating the four modulation signs \(+,-,-,+\) gives a ternary product at every degree.
4. Some choice of the modulator gives a ternary product at every degree.

The middle condition has 19 possible triples at each residue. This works with the same single choice of four signs across all \(L\) residues. It preserves the fixed nine initial blocks. It does not require the original modulator prefix from part 1 to repeat.

## Scalar finite obstruction

Write \(z=X^L\) and \(U(z)=\sum u_j z^j\). The residue output is \(p_s(z)U(z)/(1-z)^8\), since the other eight rows contribute the eight periodic denominators. For any \(2\le k\le8\) consider integer polynomials \(p\) of degree at most \(k\), normalized by \(p(0)=1\). Write \(Y=pU/(1-z)^k\). The following enumeration tests two classes:

- At orders \(k=3,\ldots,8\) test \(p(1)\ne0\).
- At order 2 test coefficients \(p\) for which \((1+z)p\) has some coefficient of absolute value greater than one.

If a tested \(p\) has a ternary prefix of \(Y\) through index \(m\), then \(m+k-\deg p\) is bounded by the last column below whenever \(m\ge k\).

| Order \(k\) | Normalized prefix pairs | Pairs satisfying the test | Tail sign trials | Largest \(m\) | Largest \(m+k-\deg p\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 36 | 25 | 128 | 7 | 7 |
| 3 | 216 | 184 | 856 | 13 | 13 |
| 4 | 1,296 | 1,163 | 3,120 | 11 | 11 |
| 5 | 7,776 | 7,426 | 17,172 | 11 | 11 |
| 6 | 46,656 | 45,582 | 99,350 | 12 | 12 |
| 7 | 279,936 | 276,340 | 581,670 | 12 | 12 |
| 8 | 1,679,616 | 1,665,555 | 3,397,376 | 12 | 12 |

Here a normalized pair comprises \(u_0=y_0=1\), all \(2^k\) choices of \(u_1,\ldots,u_k\), and all \(3^k\) choices of \(y_1,\ldots,y_k\). The equation \(pU=(1-z)^kY\) determines all \(p_1,\ldots,p_k\) successively, because \(u_0=1\). After this, each of the two next input signs uniquely determines the next output coefficient. Recur only when it is ternary. Thus the table is a complete finite check over all compatible filters, including orders below \(k\) padded with zero coefficients. Different initial pairs can produce the same polynomial. Every branch in this table dies by index 14.

Two independent implementations agreed on all per-level counts. The integer implementation first integrates \(U\) \(k\) times, solves \(p[U/(1-z)^k]=Y\) and extends the integrated recurrence. For exactness, \(|[z^n]U/(1-z)^k|\le\binom{n+k}{k}\), and the recursion for \(Y/U\) gives \(|[z^j]Y/U|\le2^j\) through the initial data, so \(|p_i|\le2^{2k}\). All intermediate absolute sums in the supplied range are bounded within the exact integer range of binary64. The second implementation uses BigInt and the original equation \(pU=(1-z)^kY\), eliminating the intermediate integrator completely. The replay records include explicit initial words attaining the displayed shifted maxima.

## From the table to the nine blocks

If \(p_s\ne0\), write \(p_s=\pm z^a q\) with \(q(0)>0\). The first nonzero output is \(\pm q(0)\), forcing \(q(0)=1\) on a ternary fifteen-block prefix, since \(a\le8\). Start with \(k=8\) and \(\deg q\le k-a\). Through index \(m=14-a\), the scalar coefficients of \(qU/(1-z)^k\) are ternary.

If \(m\ge k\), then \(m+k-\deg q\ge14\), so the last column excludes the tested class at order \(k\). If \(m<k\), the same conclusion requires a short additional observation. This case can occur only for \(k=8,a\ge7\), or \(k=7,a\ge8\); the latter is excluded by \(a\le k\). At \(k=8,a\ge7\) one has \(\deg q\le1\) and \(m\ge6\). For \(q=1+cz\), the coefficient at 1 is \(8+u_1+c\); boundedness forces \(c\in[-10,-6]\). The coefficient at 2 is \(36+8u_1+u_2+c(8+u_1)\). With \(u_1=-1\) one has \(c\in[-8,-6]\) and the coefficient at 2 is at most \(28+1-6\cdot7=-13\); with \(u_1=1\), \(c\in[-10,-8]\) and the coefficient at 2 is at most \(44+1-8\cdot9=-27\). Both contradict ternarity. The case \(\deg q=0\) already fails at index 1.

For \(k>2\), we have therefore proved \(q(1)=0\). Replace \(q\) by \(q/(1-z)\) and \(k\) by \(k-1\); the output series and \(a\) are unchanged, and \(\deg q\le k-a\) persists. If \(a>k-1\), the divisibility already contradicts the positive constant of \(q\). At order two the table forces \((1+z)q\) to be ternary. Restoring the discarded monomial and sign gives exactly part 2. The zero polynomial satisfies it as well.

Finally, the four-cycle has generating series \(U=(1-z)(1-z^2)/(1-z^4)\). Consequently its residue output is \(h_s(z)(1+z)/(1-z^4)\). The numerator has degree at most 3 and is ternary by part 2, so its copies do not overlap. This proves part 3 and closes the equivalence. For an individual scalar residue the threshold cannot be lowered uniformly to 14 tested coefficients: the order-three polynomial \(1-z-z^2+2z^3\) attains index 13 in the replay while taking a nonzero value at 1. Multiplication by \((1-z)^5\) realizes the same scalar example at denominator order eight. This sharpness example does not claim realization as one of the residues of an actual nine-block product.

**Reproduction.** Save blob ef145b97d5f4ff12870c366922e5b523a83782b6 as block-filter-integration.js and c741c0828c872bc798128c6fd14f22bf738b2597 as block-filter-direct.js. Run each with a single order argument from 2 through 8. The complete bridge between the two outputs, including the per-level counts and maximizing words, is in 61d789788249bfed41ef6469d1d79ec2b5a89b7f. The nine-block existential problem still requires an actual successful tuple or a universal obstruction.
