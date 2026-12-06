# An initial adjacent run followed by arbitrarily many singleton runs

For all integers \(a\ge2,\ m\ge1\), take an initial run of \(a\) consecutive marks followed by \(m\) singleton runs, with one missing index at each junction. At every minimum exponent \(R\ge a+2m\), if the exceptional cardinality \(a+m\) is odd, its third rising-factorial moment differs from the ordinary moment of every finite odd-cardinality support. For \(m\ge1208\) neither cardinality needs a parity assumption. Alongside the earlier result for repeated lengths at least two, this settles every positive repeated run length in the registered odd case, with arbitrary initial length, number of runs and narrow translation. [Earlier repeated lengths](../run-separation/UniversalRepeatedRuns.md) · [Registered statement and credits](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean)

There is also a theorem for an arbitrary seed. Let \(0<A<2^h\) be odd, \(h\ge1\). Begin with the occupied positions of \(A\), then adjoin \(h,h+2,\ldots,h+2m-2\). At every translation \(R\ge h+2m-1\), if \(m\ge5h+45\) the resulting exceptional moment differs from the ordinary moment of every finite support. No parity or regularity of the initial seed is required. Here \(A\) being odd simply chooses its least relative exponent to be zero.

## The arithmetic of an alternating suffix

Write \(B=2^h,\ L=2m,\ U=2^L,\ P=3A-B,\ X=A+B(U-1)/3\), and \(M=2^R\). The actual source mask is \(MX\). The case \(P=0\) is impossible. If \(P<0\), the ordinary first block \(3X=B(U-1)+3A\) contains every position in \([h,h+L)\), since \(0<3A<B\). It contains all the exceptional tail marks, as well as \(m\) intervening marks. When \(m\ge h+2\), these intervening exponents cover both the count and exponent sum of the seed with at least two marks to spare. The forced ordinary monomial exceeds the exceptional leading upper bound. All uses of this argument have \(R\) at least the bit length of \(X\); more precisely the set of all binary positions in \(3X\) is forced, even when its last bit is just beyond the first \(R\)-bit block. [Universal prefix and leading comparison](../universal-binary-prefix/FourBlockPrefix.md)

Assume now \(P>0\). The masks \(3X=P+BU\) have disjoint pieces. For \(z\ge0\), let \(\sigma(z),\kappa(z)\) be the sums of the squares and cubes of its binary powers, respectively, and \(e_j(z)\) the elementary sums of those powers. Define
\[
 D=\sigma(3X)-6\sigma(X)-3X^2,\qquad
 E=60e_3(X)-6e_3(3X)-6XD.
\]
By the four-block formula, binary positions in
\[
 Y=(D+2^R E)\bmod 2^{R+L}
\]
force ordinary marks at those positions translated by \(2R\). Indeed \(R\ge h+L-1\ge L\) and the known high word is determined modulo \(2^{2R+1}\). In particular its low two bits are zero, keeping these forced marks separate from the linear prefix. [Earlier four-block theorem](../universal-binary-prefix/FourBlockPrefix.md)

The exact quadratic coefficient is \(D=d_0+d_1U+d_2U^2\), where
\[
 d_0=\sigma(P)-6\sigma(A)+2B^2/5-P^2/3,\qquad d_1=-2PB/3,\qquad d_2=4B^2/15 .
\]
In the ring of rationals with odd denominator, \(E\equiv e_0\bmod U\), with
\[
 e_0=P^3/27+2P\sigma(A)+P\sigma(P)-2PB^2/15
       +20\kappa(A)-2\kappa(P)-20B^3/63.
\]
For these identities use \(\sigma(X)=\sigma(A)+B^2(U^2-1)/15\) and \(\kappa(X)=\kappa(A)+B^3(U^3-1)/63\). For \(3X\) add \(B^2U^2,B^3U^3\) to the corresponding sums of \(P\). Substitution into \(6e_3(x)=x^3-3x\sigma(x)+2\kappa(x)\) gives the cubic constant by setting \(U=0\). Thus \(Y\) is the residue of \(d_0+2^L d_1+2^{2L}d_2+2^R e_0\).

## Binary periods with two protected denominators

The congruence \(d_0\equiv B^2/15\pmod{\mathbb Z}\) follows from \(3\mid B^2-P^2\). This fixes the exact reduced denominator 15 and its numerator modulo 15. The reduced denominator of \(e_0\) is 189 or 945. The term \(P^3/27\) contributes the full factor \(27\), and only \(-20B^3/63\) has a seven in its denominator. The three \(d_i\) have denominators dividing 15.

For an odd reduced denominator \(b>1\), extracting \(l\) low bits from a rational \(t/b\) leaves \((t-bz)/(b2^l)\), where \(0\le z<2^l\) has \(bz\equiv t\bmod2^l\). This preserves the reduced denominator. If \(|t|<2^l\), the new numerator is strictly between \(-b\) and zero. Thereafter the binary digits are periodic; one period has the population of \(j(2^k-1)/b\) for some \(j\) prime to \(b\), where \(k\) is the order of two modulo \(b\). The finite verifier checks every such numerator. The minima needed in the proof are

| \(b\) | 3 | 7 | 15 | 21 | 35 | 105 | 189 | 945 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Period | 2 | 3 | 4 | 6 | 12 | 12 | 18 | 36 |
| Minimum ones per period | 1 | 1 | 1 | 2 | 5 | 4 | 7 | 15 |

On \([0,L)\), the state starts at \(d_0\). On \([R,R+L)\), adding \(e_0\) creates exact denominator valuations three at the prime 3 and one at 7. Shifting past bits preserves them, and later additions of \(d_1,d_2\), if present, cannot cancel them. There is at most one such boundary strictly inside this upper interval. Every state at a boundary has magnitude less than \(96 B^3\): \(|d_0|<12B^2,\ |d_1|<2B^2,\ |d_2|<B^2,\ |e_0|<50B^3\), and a rightward shift raises the magnitude by at most one. Since its denominator is at most 945, its numerator has magnitude below \(2^t\), with \(t=3h+17\).

Consequently the population of the two disjoint intervals is at least
\[
 \frac{3(L-t-3)}{4}+\frac{7}{18}(L-2t-70)
 =\frac{41L-55t-1061}{36}.
\]
In the lower interval the numerator of the denominator-15 state, modulo 15, stays in the doubling orbit of 1. Integer additions preserve this orbit, and division by powers of two permutes it. Once the state is proper negative, its numerator is one of \(-14,-13,-11,-7\); the associated four-bit cycle has exactly three ones. Thus the lower piece loses at most three incomplete-period bits. In the upper interval each of the at most two upper pieces loses at most \(t\) transient bits and 35 bits of an incomplete length-36 cycle. These lower bounds remain valid on shorter pieces as well. If \(m\ge5h+45\), then \(46m\ge201h+2068\); the bound gives at least \(m+h+2\) high marks. The source has \(n=m+|\operatorname{bits}(A)|\le m+h\) marks, all below \(2R\). A monomial on \(n+2\) of the high marks, each at exponent \(\ge2R\), exceeds the exceptional moment. This proves the arbitrary-seed theorem.

## A uniform bound independent of the initial run

For the one initial run set \(A=2^a-1,\ h=a+1,\ V=2^a\), so \(P=V-3>0\) and \(R\ge a+L\). The constants simplify:
\[
\begin{aligned}
 D={}&-16/3+2V-2V^2/5+(4V-4V^2/3)U+16V^2U^2/15,\\
 e_0={}&192/7-4V-26V^2/15+506V^3/945 .
\end{aligned}
\]
For example \(\sigma(P)=(V^2-13)/3\), \(\kappa(P)=(V^3-57)/7\), since the bit at exponent one is removed from \(V-1\). The displayed expressions put ten fixed rational coefficients at positions linear in \(a,L,R\). At coincident positions add the coefficients.

During \([0,L)\) the reduced denominator is 3 before the \(-2V^2/5\) term and 15 after it. No term involving \(U\) can enter this interval. There are at most three pieces. During \([R,R+L)\) the denominator always has a factor seven. At \(R\) the only seven-term is \(192/7\). Before \(R+3a\) the other possible denominator factors divide 15; hence the reduced denominator is one of \(7,21,35,105\). At \(R+3a\) the seven cannot cancel because \(192\cdot135+506\,2^{3a}\not\equiv0\bmod7\). Here \(2^{3a}\equiv1\bmod7\). The additional coefficient \(506/945\) introduces a factor 27 which no other term can cancel. The remaining denominator is 189 or 945. Every upper piece therefore has limiting one-density at least \(1/3\). There are at most eleven pieces even if each displayed term creates a separate internal boundary.

The ten absolute coefficients sum to less than 50. By including the window endpoints, at most twelve shifts occur; each changes state magnitude by at most one in addition to the fixed coefficients. Thus all state numerators have magnitude below \(945\cdot62<2^{16}\), independent of \(a,m,R\). The two intervals force at least
\[
 \frac{L-3(16+3)}4+\frac{L-11(16+35)}3
 =\frac{7L-2415}{12}
\]
high marks. This is at least \(m=L/2\) when \(m\ge1208\).

The low ordinary prefix \(3X=V-3+2VU\) has exactly \(a\) marks. In the notation of the ordered run-start identity, the seed followed by singleton runs is a single core with \(g=m\) lost starts and no free singletons. Each forced high mark covers a distinct lost start, since its exponent is at least \(2R+2\) and each lost start is below \(2R\). With \(m\) high marks the ordinary size is at least \(n=a+m\), and the exponent sum exceeds the exceptional sum by at least \(n\). The leading comparison rules out equality when \(n\ge5\), regardless of parities. For \(m<1208\) the exceptional support has at most 1208 maximal runs. The earlier 468,747-run theorem already excludes it whenever both cardinalities are odd, including \(n=3\). [Run-start identity and leading comparison](../ordered-run-starts/OrderedRunStarts.md) · [Earlier bounded-run theorem](../leading-term/UnboundedRuns.md)

## Excluding wide translations as well

For every odd seed \(0<A<2^h\) and every \(m\ge4096(h+1)\), the separation holds for all
\[
 R\ge\lceil 7m/8\rceil .
\]
Here \(R\) is the minimum positive exponent. The width is \(h+2m-1\), so the theorem includes exceptional supports spanning more than twice their minimum exponent. The preceding result covers \(R\ge h+2m-1\). In the remaining range \(h+1\le R<h+2m-1\), write \(s=\min(R,L)\). The forced linear mask \(u=(3X)\bmod4M=P+cM\) has \(c=0\) for \(P>0\) and \(c=4\) for \(P<0\). In either case \(BU\) is divisible by \(4M\).

For \(P>0\), set \(t_2=\sigma(P),\ t_3=\kappa(P)\). For \(P<0\), set
\[
 t_2=\sigma(3A)-B^2/3,\qquad t_3=\kappa(3A)-B^3/7 .
\]
When \(P<0\), the binary powers of \(u\) comprise those of \(3A<B\) plus every power at positions \(h,\ldots,R+1\). Thus in both signs \(\sigma(u)=t_2+(cM)^2/3,\ \kappa(u)=t_3+(cM)^3/7\). Define
\[
\begin{aligned}
 d_0&=t_2-6\sigma(A)+2B^2/5-P^2/3,& d_1&=-2PB/3,& d_2&=4B^2/15,\\
 e_0&=P^3/27+2P\sigma(A)+Pt_2-2PB^2/15+
       20\kappa(A)-2t_3-20B^3/63 .
\end{aligned}
\]
The exact high word modulo \(2^{R+s}\) is the residue of
\[
 (d_0-c)+d_1U+d_2U^2+Me_0+BU/M .
\]
Indeed the four-block formula gives \(Y=G+M(H-2uG)\) modulo \(2^{R+s}\), where \(G=(3X-u)/M+12e_2(X)-2e_2(u)\) and \(H=60e_3(X)-6e_3(u)\). Write \(G_*=12e_2(X)-P^2+t_2-c\). Expansion gives \(G\equiv BU/M+G_*-2cPM\bmod M^2\). Multiplying \(BU/M\) in \(-2MuG\) contributes \(-2PBU\) modulo \(2^{R+s}\). Substituting the power sums of \(X\) gives \(G_*-2PBU=(d_0-c)+d_1U+d_2U^2\). In the remaining coefficient of \(M\), we may set \(M=U=0\), since both are multiples of \(2^s\). Its constant is
\[
 -2cP+[60e_3(X)]_{U=0}-P^3+3Pt_2-2t_3-2P(d_0-c)=e_0 .
\]
All calculations here use rationals with odd denominators, after cancelling the displayed Newton coefficient factors.

The extra power \(BU/M\) can split the low interval \([0,s)\) in two and the upper interval \([R,R+s)\) in at most three pieces including the possible \(U\) or \(U^2\) boundary. In both signs the initial reduced denominator is 15. For \(P>0\) the congruence \(d_0\equiv B^2/15\bmod\mathbb Z\) gives the three-ones cycle. For \(P<0\) it gives \(d_0\equiv-4B^2/15\bmod\mathbb Z\) instead, so the cycle has one one. Indeed \(P^2\equiv B^2\bmod3\). The term \(P^3/27\) gives the upper state denominator a factor 27. The terms containing denominator 7 in \(e_0\) combine to \(-20B^3/63\) for \(P>0\), and \(-2B^3/63\) for \(P<0\). Thus the upper pieces have denominator 189 or 945 in both signs. The same magnitude estimates as above give state numerators below \(2^t\), \(t=3h+17\). Specifically \(0<3A<B\) in the negative case gives \(|t_2|<B^2, |t_3|<B^3\), and the adjustments \(-c\), \(+1\) fit the \(96B^3\) bound.

For populations \(q_0,q_1\) in the two intervals, let \(k=3\) for \(P>0\) and \(k=1\) for \(P<0\). The period counts imply
\[
 q_0\ge k(s-2t-6)/4,\qquad q_1\ge 7(s-3t-105)/18 .
\]
Hence \(2q_0+3q_1\ge8s/3-(13t+263)/2\) for positive \(P\), or at least \(5s/3-(9t+251)/2\) for negative \(P\). Both error terms are less than \(m/20\), since \(t\le m/200\) and \(m\ge8192\). Each lower high-word mark contributes at least \(2R\) to the exponent sum and each upper mark at least \(3R\). For negative \(P\) also include the linear marks at \([R+h,2R+1]\), whose sum is at least \(3R(R-h)/2\). These are disjoint because the first two high-word bits are zero. Thus the forced ordinary exponent sum, divided by \(mR\), is at least \(7/3-1/20\) for positive \(P\); for negative \(P\) it is at least \(35/24-1/20+(3/2)(7/8-1/4096)\). Each exceeds \(9/4\).

For comparison with the full source, \(n=m+|\operatorname{bits}(A)|\) satisfies \(n+2\le257m/256\). The suffix offsets average \(h+m-1\), and every seed offset is below \(h\), giving \(\sum T\le n(R+h+m)\). Also \(\log_2(n+2)\le m/32\). For \(k=\lfloor m/32\rfloor\ge256\), induction gives \(2^k\ge64k+62\ge2m\ge n+2\). Consequently
\[
 \sum T+\log_2((n+2)!)\le (257/256)m(R+(265/256)m)
 \le \frac{257\cdot489}{256\cdot224}mR <\frac94mR .
\]
In both signs of \(P\) a single forced ordinary monomial exceeds the exceptional leading upper bound.

The independent exact replay compares the residual expressions with elementary sums of the actual binary masks, and decodes the bitstream with denominator 945 at every breakpoint. It checks every coprime period numerator, 6,132 arbitrary-seed profiles including 1,533 at the strengthened narrow boundary, and 210 initial-run profiles, including 60 at or above the uniform cutoff. A further 775 wide profiles independently compare the full high mask for both signs of \(P\), including 13 at both the large-suffix and minimum-shift boundaries. [Replay](verify_alternating_suffix.cjs) · [Exact output](alternating-suffix-check.json)
