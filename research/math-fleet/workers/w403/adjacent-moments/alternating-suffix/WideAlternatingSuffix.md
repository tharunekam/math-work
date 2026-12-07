# When an alternating suffix crosses the narrow window

Let \(W_d(S)=\sum_{I\subseteq S}(d)_{|I|}\,2^{\sum I}\), where \(S\) contains distinct positive integer exponents and the rising factorial is used. Let \(0<A<2^h\) be odd, \(h\ge1\), and append \(m\ge1\) alternating marks to its occupied positions. Thus the actual exceptional exponents are
\[
 T_0=(R+\operatorname{bits} A)\ \cup\
           \{R+h+2j:0\le j<m\},\quad R\ge1.
\]
Put \(n=\operatorname{popcount}(A)+m\), \(B=2^h\), \(W=h+2m\), \(L=\min(R,W)\), and \(P=3A-B\ne0\). The largest exceptional exponent is \(R+W-2\). A finite ordinary support \(S\) can have any cardinality, parity, or maximum.

* **All seeds.** If \(L\ge 2h+8+4\lceil(n+5)/3\rceil\), then \(W_1(S)\ne W_3(T_0)\). At fixed seed and long tail this admits genuinely wide exceptional supports with maxima approaching \(5R/2\).
* **All seeds, wider still.** Suppose \(h+1<R\le W\). The same exclusion holds if
\[
 41R-138h-1861\ge36(n+2),\qquad
 R(96R-360h-5178)\ge36\{n(R+h)+m^2\}.                              \tag{1}
\]
In particular it suffices that \(R\ge\lceil9n/10\rceil+10h+200\). For any fixed seed this allows the maximum to approach \(29R/9>3R\) as \(m\) grows.
* **Arbitrary additional tail.** For either sign of \(P\), put \(F=(41R-138h-1861)/36\) and \(D=R(96R-360h-5178)/36\). Add any disjoint finite set \(H\) of exponents at least \(4R\), provided
\[
 |H|+n+2\le F,\qquad \sum_{e\in H} e+n(R+h)+m^2\le D.                \tag{2}
\]
Then \(W_1(S)\ne W_3(T_0\cup H)\). For a concrete family take \(A=3,h=3,m\ge1024,R=m\). **Every** subset \(H\subseteq[4R,5R]\) of at most \(\lfloor m/32\rfloor\) marks is allowed. The alternating core itself reaches \(3R+1\) and contains an adjacent pair; the chosen distant marks can vary independently. The relative span can also be unbounded under the weighted budget (2): for one additional mark its admissible maximum has order \(m^2\). Whenever \(|T_0|+|H|\) and \(|S|\) are odd, this is an infinite family in the actual registered wide H1.

The [earlier narrow alternating-suffix theorem](AlternatingSuffix.md) already covers every positive initial run followed by singleton runs at the registered narrow translations, and any seed with \(m\ge5h+45\) and \(R\ge W-1\). Its quadratic denominator 15, cubic denominator 189 or 945, and original density calculation are used here with full credit. The distinct advance is the explicit carry correction when \(R<W-1\), turning the same period information into a deterministic exclusion for wider cores, including the optional free tail. An earlier [wide-tail theorem](../universal-binary-prefix/WidePeriodicTails.md) allowed distant marks for a different seven-position periodic core with its core inside the narrow window. The present argument neither supersedes nor relies on an absence of all other shapes. The adjacent-support question is due to @kamijyojapan and the moment formulation to @RoaringRagnar.

## Which ordinary word is forced?

Write \(M=2^R\) and \(X=A+B(4^m-1)/3\), so \(3X=P+2^W\). All ordinary exponents below \(R\) are absent if the moments agree: the first differing least dyadic bit cannot cancel its odd singleton coefficient. The low ordinary mask through position \(2R-1\) is therefore \(M b\), \(b=3X\bmod M\). Define \(\sigma(x)=\sum_{i\in\operatorname{bits}x}4^i\), \(\kappa(x)=\sum_{i\in\operatorname{bits}x}8^i\), and \(e_j(x)\) to be the \(j\)-th elementary symmetric function of the set-bit weights. If \(M^2Y\) is the remaining ordinary mask, comparison modulo \(M^3\) gives
\[
 Y\equiv(3X-b)/M+12e_2(X)-2e_2(b)\pmod M.                         \tag{3}
\]
This formula uses the full exceptional mask, regardless of its span. Indeed \(W_3(T_0)\equiv1+3MX+12M^2e_2(X)\); on the ordinary side the corresponding expression is \(1+Mb+M^2(Y+2e_2(b))\).

Assume first \(P>0\). Under the first theorem's numeric condition, \(P<2^{h+1}<M\). With 
\[
 d_0=\sigma(P)-P^2/3-6\sigma(A)+(2/5)B^2,
\]
the bottom \(L\) bits of \(Y\) equal those of \(d_0+E\), where \(E=2^{W-R}\) when \(W\ge R\), and \(E=0\) otherwise. To check this write \(3X=P+2^W\), \(\sigma(X)=\sigma(A)+B^2(16^m-1)/15\) in (3). If \(W<R\), the full \(3X\) is below \(M\) (the high bit is at \(W\), with \(P<2^W\)); the extra terms in \(12e_2(X)-2e_2(P+2^W)\) are divisible by \(2^W\). If \(W\ge R\), \(b=P\) and exactly the displayed carry \(E\) remains modulo \(2^L\).

The integer \(N=15d_0\) satisfies \(|N|<150B^2\) and \(N\equiv B^2\bmod15\). For size use \(|\sigma(P)-P^2/3|\le 2P^2/3\), \(P<2B,\ \sigma(A)<B^2\). For the congruence use \(P\equiv-B\bmod3\). After the bottom \(t=2h+8\) binary digits of \(N/15\), the state numerator is strictly between \(-15\) and zero: subtract the residue multiple \(15z\) and divide by \(2^t>|N|\), using coprimality to exclude zero and \(-15\). Its subsequent repeating four-bit word has three ones because the possible negative numerator classes are the orbit of \(-B^2\) modulo 15, namely \(14,7,11,13\). Adding \(E\) can lose at most three of the counted ones, even if it enters from below the cutoff. In a repeating word with no one-run longer than three a single carry erases at most three set bits before it stops or leaves the truncated word. So the interval of ordinary exponents \([2R,2R+L)\) contains at least \(3\lfloor(L-t)/4\rfloor-3\) forced marks whenever \(L\ge t\). The first threshold makes this at least \(n+2\). Also
\[
 \sum T_0\le n(R+h)+m(m-1) \le 2nR
\]
because that threshold gives \(R\ge h+n\). The forced marks thus suffice in both count and sum.

For \(P<0\), we have \(-2^h<P<0\), so the ordinary low word contains every relative position in \([h,L)\): modulo \(2^L\) it is \(2^L+P\). Write \(k=L-h\ge4n/3+2\). The first \(n\) of these marks have exponent sum \(n(R+h)+n(n-1)/2\). The remaining at least \(n/3\) marks are each at least \(R+h+n\ge2n\), more than covering the possible remaining deficit \(n(n-1)/2\). There are at least \(n+2\) forced marks in total.

In each case use the leading comparison: any \(J\subseteq S\) with \(|J|\ge n+2\) and \(\sum J\ge\sum T_0\) satisfies \(W_1(S)\ge|J|!2^{\sum J}>W_3(T_0)\). Indeed the exceptional top term is \(((n+2)!/2)2^{\sum T_0}\) and its normalized reciprocal moment is below two, as in the [full leading comparison](../arbitrary-remote-supports/ReverseNarrowCardinality.md).

## The extra cubic correction beyond the narrow window

Now \(P>0,\ h+1<R\le W\), so \(b=P\). Work modulo \(M^4\). Denote
\[
 G=(3X-P)/M+12e_2(X)-2e_2(P).
\]
The mixed terms from one upper ordinary mark and a lower ordinary mark contribute \(2MPY\) after division by \(M^2\), so
\[
 Y\equiv G+M[60e_3(X)-6e_3(P)-2P G]\pmod{M^2}.                  \tag{4}
\]
The exact quadratic expression is \(G=d_0+2^{W-R}+(4P/3)2^W+(4/15)2^{2W}\). Substitution in (4) gives
\[
 \boxed{\quad Y\equiv d_0+M e_0+2^{W-R}-(2P/3)2^W\pmod {M^2},\quad}       \tag{5}
\]
where the same previously computed coefficient is
\[
 e_0=P^3/27+2P\sigma(A)+P\sigma(P)-2PB^2/15
       +20\kappa(A)-2\kappa(P)-20B^3/63.
\]
Specifically \(X\equiv P/3,\ \sigma(X)\equiv\sigma(A)-B^2/15,\ \kappa(X)\equiv\kappa(A)-B^3/63\bmod M\). Use \(6e_3(x)=x^3-3x\sigma(x)+2\kappa(x)\); all divisions in (5) have odd denominators. The term \(-2PM2^{W-R}\) accounts for the change from \(+4P/3\) to \(-2P/3\). Omitting that term would not give the actual ordinary prefix for a wide core.

Let \(f_{\rm lo},f_{\rm hi}\) count the forced ordinary marks in \([2R,3R)\) and \([3R,4R)\). The lower word retains the \(3/4\) density above, with a single possible carry, so
\[
 36 f_{\rm lo}\ge27R-54h-405.
\]
If \(R<2h+8\) its right-hand side is negative and no transient assumption is required. In the upper word, at most one of the two extra terms in (5) starts strictly inside the interval: their positions \(W-R\) and \(W\) differ by exactly \(R\). After removing the first \(R\) digits of \(d_0\), the remaining state still has denominator 15. Adding \(e_0\) gives exact denominator 189 or 945. Only \(P^3/27\) has 3-adic valuation \(-3\), while only \(-20B^3/63\) has negative 7-adic valuation. Since \(P\equiv-B\bmod3\) and \(B\) is a power of two, neither valuation cancels. Every new addition has denominator dividing 15 and cannot remove these factors; binary shifts preserve the reduced denominator.

For the transient estimate, \(|d_0|<10B^2\) and the seven displayed summands of \(e_0\) in absolute value total less than \(50B^3\), using \(P<2B\), \(\sigma(P)\le P^2\) and \(\kappa(P)\le P^3\). Shifting through an initial block has absolute value at most one plus the previous absolute value. A boundary at the lower endpoint, a carry, and the only possible later boundary contribute at most \(2+4B/3\) altogether. Thus every upper-segment initial state has magnitude \(<96B^3\), and its numerator magnitude is \(<945\cdot96 B^3<2^{3h+17}\). After \(3h+17\) digits it is in the strictly negative reduced-numerator interval for that denominator. The periods for 189 and 945 have lengths 18 and 36; the minimum numbers of ones over every unit numerator are 7 and 15. These finite facts are replayed over all 108 and 432 unit numerators. A segment can discard its transient and at most 35 trailing digits. There are at most two upper segments, hence
\[
 36 f_{\rm hi}\ge14(R-2(3h+17)-70)=14R-84h-1456 .
\]
Consequently the guaranteed count and exponent sum are at least the \(F,D\) above. The two inequalities in (1) give the leading contradiction for positive \(P\). To verify the simpler threshold, note that \(R\ge.9n+10h+200\) gives the count inequality directly. It also gives \((96R-360h-5178)/36\ge (5/3)R+.9n\). Since \(h\le R/10\) and \(R\ge.9n\), \((5/3)R^2-.2nR\ge1.17n^2\ge m^2\), proving the desired exponent sum comparison.

Finally every additional exponent at least \(4R\) is invisible modulo \(M^4\). Thus (5) and the same \(F,D\) are unchanged after adding \(H\); condition (2) is exactly the sufficient terminal count and exponent budget with the enlarged support. For \(A=3,h=3,R=m\), \(F=(41m-2275)/36\) and \(D=m(96m-6258)/36\). At \(m\ge1024\), direct substitution gives \(F\ge m+2+m/32+2\) and \(D\ge (m+2)(m+3)+m^2+5m^2/32\), proving the advertised family.

## Negative initial remainder: the same wide and remote theorems

The negative case needs different coefficients because the truncated lower ordinary word contains a long one-run. Put \(a=-P>0\), \(b=M+P=M-a\). Since the low \(R\) bits of \(b\) are the complement of \(a-1\),
\[
 \sigma(b)=M^2/3+s,\quad s=-1/3-\sigma(a-1),\qquad
 \kappa(b)=M^3/7+k,\quad k=-1/7-\kappa(a-1).
\]
Set \(d_-=s-1-P^2/3-6\sigma(A)+2B^2/5\). With \(e_-\) equal to the earlier \(e_0\) display after substituting \(s,k\) for \(\sigma(P),\kappa(P)\), the true upper word is
\[
 Y\equiv d_-+M e_-+2^{W-R}-(2P/3)2^W\pmod{M^2}.                    \tag{6}
\]
Indeed in (4) use \(b\), not \(P\), throughout. The quotient \((3X-b)/M\) is \(2^{W-R}-1\); the quadratic \(-b^2\) contributes an extra \(-2MP\). When the bracket \(-2bG\) is expanded, the \(-1\) in \(d_-\) contributes \(+2P\), cancelling the extra \(-2P\) at the cubic level. The complement formulas give (6) with no interpretation of power sums on negative integers.

Here \(15d_-\equiv B^2-5\pmod{15}\), of reduced denominator 15. The repeating lower four-bit segment now has **one** occupied bit, since the negative residues of \(B^2-5\) are 1 or 4 and shifts preserve their orbit. Its longest run is one, hence \(36 f_{\rm lo}\ge9R-18h-135\) with the same \(2h+8\) transient. The cubic state still has the unique full \(3\)-valuation \(-3\). Its potential terms of negative 7-valuation combine to \((18-20B^3)/63\), which retains that valuation because \(B^3\equiv1\pmod7\). All its state-size estimates remain valid (\(|P|<B,\ |s|\le B^2+1/3,\ |k|\le B^3+1/7\)). Thus the same \(36 f_{\rm hi}\ge14R-84h-1456\) holds.

In addition, all \(R-h\) ordinary low exponents \(R+h,\ldots,2R-1\) are forced. With each valued only at \(R\), the total forced count is at least \((59R-138h-1591)/36\), and its total exponent sum at least \(R(96R-324h-4638)/36\). Both dominate the positive-case \(F,D\). This proves that (1) and the remote budget (2) apply to **every** seed. Using the actual exponent sum of these low marks additionally gains \((R-h)(R+h-1)/2\). Therefore for \(P<0\) it already suffices that
\[
 R\ge\lceil3n/4\rceil+10h+200,\qquad h+1<R\le W.
\]
Indeed the improved area is at least \((19/6)R^2-(10h+200)R\), hence at least \((13/6)R^2+.75nR\). Since \(h\le(R-.75n)/10\) and \(R\ge.75n\), subtracting \(n(R+h)+n^2\) leaves at least \((13/6)R^2-.35nR-.925n^2>0\). The count inequality follows immediately from \(59R-138h-1591\ge36(n+2)\). At fixed negative seed this admits a maximum approaching \(11R/3\).

## A residue criterion for the upper-period density

There is further information beyond the unrestricted minima of the two cycle populations. In both signs the integer \(945e_\pm\) is congruent to \(7B^3\pmod9\). This follows by reducing the displayed coefficients: \(35P^3-126PB^2-300B^3\equiv7B^3\) since \(P^3\equiv-B^3\bmod9\); the negative complement terms \(-315P+270\) vanish modulo 9. Modulo 7 this scaled numerator is \(1\) for \(P>0\) and \(5\) for \(P<0\), since \(B^3\equiv1\bmod7\). All initial or boundary additions to the upper state have denominators dividing 15. Their products with 945 vanish modulo 63. An emission followed by a binary shift therefore only multiplies these residue classes by an inverse power of two.

Write \(b\in\{189,945\}\) for the upper reduced denominator. For any settled negative numerator \(-j\), some integer \(a\in[0,5]\) satisfies
\[
 (945/b)j2^a\equiv-7(-1)^h\pmod9,\qquad
 (945/b)j2^a\equiv\begin{cases}-1&(P>0),\\-5&(P<0)\end{cases}\pmod7 .
\]
The period six suffices for both moduli. Enumerating all \(1\le j<b\) prime to \(b\), and allowing either parity of \(h\), gives these exact restricted minima:

| Sign of \(P\) | Denominator | Allowed unit numerators | Minimum ones per period |
|---|---:|---:|---:|
| positive | 189 | 18 | 7 of 18 |
| positive | 945 | 72 | 18 of 36 |
| negative | 189 | 18 | 9 of 18 |
| negative | 945 | 72 | 15 of 36 |

The choice of denominator is explicit:
\[
 b=945\quad\Longleftrightarrow\quad P\,2^R\not\equiv3\pmod5.
\]
The scaled numerator of \(e_\pm\) is \(-PB^2\bmod5\); the shifted fraction \(d_\pm\) contributes \(3B^2\,2^{-R}\bmod5\). All upper boundaries have denominator dividing 3, so cannot change presence of a five in the reduced denominator. Thus \(f_{\rm hi}\ge\eta(R-2(3h+17)-70)\) using the corresponding density \(\eta\) from the table. For \(P>0\) and \(P\,2^R\not\equiv3\bmod5\) one may use \(\eta=1/2\). It suffices then that
\[
 R\ge \lceil4n/5\rceil+12h+200,\qquad h+1<R\le W .
\]
The forced count is at least \(5R/4-9h/2-253/4\); the exponent sum is at least \(R(3R-12h-357/2)\), hence at least \(R(2R+.8n)\) by the threshold. From \(h\le R/12\) and \(R\ge.8n\) we have \(2R^2-(.2+1/12)nR>n^2\), giving the leading comparison. In particular this sharpened positive case admits a maximum approaching \(7R/2\); when \(5\mid P\) the condition holds for every translation.

## Replay

The [standalone integer verifier](verify-wide-alternating-suffix.cjs) reconstructs 2,995 quadratic prefixes and 1,800 independent complete cubic comparison rows from ordinary and exceptional elementary moments, including 929 and 1,044 genuinely wide rows, respectively. Of the cubic rows, 602 have negative initial remainder, including 197 instances passing the sharper negative count/area inequalities. It checks the finite denominator cycles, all restricted residue classes, the predicted conductor on every row, and the long range in which the cubic correction crosses one of the word endpoints. At \(h=3,m=R=4096\) the actual two upper words contain 3,070 and 2,161 marks, against an exceptional core of 4,098. Seven explicit quadratic-tail and three cubic-tail examples additionally test full modular invariance under boundary admissions. The [receipt](wide-alternating-suffix-check.json) contains the counts and actual large prefixes. The descent agent independently checked the quadratic and cubic wide corrections for both signs and the leading area comparisons. This is a research proof, not a formal acceptance of the complete registered H1.
