# All third coefficients on degenerate 47-smooth rectangles

Let \(a<b\) and \(h<k\) be positive integers. A positive integer \(x\) is a marked input of \((a,b,c)\) if \((1+ax)(1+bx)(1+cx)\) is a square. Write
\[
 U=1+ah,\quad V=1+bh,\quad P=1+ak,\quad Q=1+bk.
\]
Suppose the four entries have all their prime factors at most 47. Call the rectangle degenerate when the signed identity \(UQ+P+V-PV-U-Q=0\) has a nonempty proper zero subsum.

**Theorem.** There are exactly 4,516 degenerate rectangles, with 3,291 distinct ordered coefficient pairs \((a,b)\). Exactly 1,435 admit an integer \(c>b\) on which both \(h,k\) are marked. Each of these admits infinitely many such coefficients. The complete list over all 1,435 consists of 1,611 explicit Pell progressions. The other 3,081 admit none. The tables specify the least proper coefficient of each admissible rectangle by its canonical Pell seed and exponent. For 496 rectangles this minimum exceeds \(10^{100}\).

The largest coordinate among \(a,b,h,k\) is 6,243,584 and the largest \(Q\) is 18,487,252,225. No coefficient or input cutoff enters the theorem.

## Finite enumeration of the rectangles

The identity follows by expanding \((U-1)(Q-1)=(V-1)(P-1)\). We have \(UQ>PV>Q>\max(P,V)>U\). Indeed \(UQ-PV=(b-a)(k-h)>0\). Also \(P/Q>a/b\) and \(aV>b\). No opposing pair is equal, so a proper vanishing sum and its complement must each have three terms. The part containing \(UQ\) must therefore express it as the sum of two negative-side magnitudes. It exceeds \(U+Q\), and \(UQ-PV<Q\). The sole possible partition has \(UQ=PV+U\) and \(P+V=Q\).

Writing \(w=b-a\), \(\delta=k-h\), this is \(wk-bh=1\). In particular \((a,b)=(h,k)=(b,k)=1\), where parentheses here mean greatest common divisor. The entries become
\[
 (U,V,P,Q)=(w\delta,wk,b\delta,bk+1).
\]
Thus \(N=Q-1\) and \(N+1\) are consecutive 47-smooth integers. We use the complete small-summand source of Rafael von Känel and Benjamin Matschke, supplied as author-rows-small-summand.txt alongside the earlier P15 source audit. It contains 24,391 author rows; extracting the rows with a summand 1 gives exactly 1,500 eligible \(N\ge3\). The full theorem is conditional only on the published complete S-unit enumeration and the exact calculations recorded here.

Two integer enumerations agree on the full quadruple list.

* Since \(P(Q-P)=U(Q-1)\), \(P\) is an idempotent modulo \(N\). Enumerate all 21,628 idempotents by Chinese remaindering 0 or 1 at each full prime power of \(N\). Keep \(1<P<Q-1\) with \(P,V=Q-P\) smooth, then compute \(U=PV/N\). Recover \(h=\gcd(U-1,V-1)\), \(a=(U-1)/h,\ b=(V-1)/h,\ k=(P-1)/a\), and check every incidence exactly.
* Independently partition the full prime powers of \(N\) into coprime factors \(b,k>1\). The unique possible \(0<h<k\) is \(k-b^{-1}\pmod k\), taking the inverse in \(1,\ldots,k-1\). Put \(w=(1+bh)/k,\ a=b-w,\ \delta=k-h\) and test positivity and smoothness of \(w,\delta\).

## Every admissible third coefficient

Let \(\mathrm{sf}\) denote positive squarefree kernel. The two mark tests are equivalent to \(1+hc=d_1u^2,\ 1+kc=d_2v^2\), with \(d_1=\mathrm{sf}(k\delta)\) and \(d_2=\mathrm{sf}(b\delta Q)\). Set
\[
 D=\mathrm{sf}(hkd_1d_2),\quad T=\sqrt{hkd_1d_2/D},\quad r=\sqrt{k\delta d_1}.
\]
The last square root is integral by the definition of \(d_1\). With \(X=kd_1u,\ Y=Tv\), the complete system is
\[
 X^2-DY^2=r^2,\qquad kd_1\mid X,\quad T\mid Y.
\]
Conversely the divisibilities give \(k(d_1u^2-1)=h(d_2v^2-1)\). Coprimality of \(h,k\) makes \(c=(d_1u^2-1)/h\) an integer. Take the nonnegative coordinates and retain \(c>b\). For the seven \(D=1\) cases, factor \((X-Y)(X+Y)=r^2\). Exhaustion gives no proper coefficient.

For nonsquare \(D\), let \(\epsilon=P_0+Q_0\sqrt D>1\) be the fundamental positive integral norm-one unit. The archived exact generalized Pell routine gives all seeds \(\alpha_i=X_i+Y_i\sqrt D\) with \(r\le\alpha_i<r\epsilon\), in increasing order. Every positive solution is a unique \(\alpha_i\epsilon^n,\ n\ge0\). For each prime dividing \(kd_1 T\) we compute the entire set of compatible exponents on each seed.

Divide out the common prime power from the seed coordinates, up to the precision needed for the two divisibilities. Multiplication by a norm-one unit preserves their common valuation. If both coordinates still require divisibility by the prime, the primitive orbit misses the requested pair. If only one coordinate must vanish modulo \(p^e\), its companion is a unit when a hit occurs. Write \(\epsilon^j=P_j+Q_j\sqrt D\). The return condition from a hit is \(DQ_j=0\bmod p^e\) for the \(X\)-axis test \(X=0\), and \(Q_j=0\bmod p^e\) for the \(Y\)-axis test \(Y=0\). Thus every nonempty set of exponents is a single complete residue class.

At the first prime level the program iterates until this axis stabilizes. The split, inert and ramified norm-one actions have periods dividing \(p-1,p+1,2p\) respectively at odd \(p\); direct iteration also handles \(p=2\). If \(t\) stabilizes an axis at level \(e\), its new minimal period is \(t\) or \(pt\). Indeed
\[
 Q_{pt}=Q_t\bigg(pP_t^{p-1}+
 \sum_{\substack{3\le j\le p\\j\ {\rm odd}}}
 {p\choose j}P_t^{p-j}(DQ_t^2)^{(j-1)/2}\bigg).
\]
At a stabilizing step \(DQ_t^2\equiv0\bmod p\), so the bracket supplies the extra factor \(p\), including \(p=2\). Test the old period and then the at most \(p\) lifts of the old hit. Combining the resulting per-prime cosets by generalized Chinese remaindering either excludes the seed or gives every admissible exponent. An admissible residue gives arbitrarily large \(c\). Across all seeds this gives 1,611 nonempty cosets, with at most nine on any rectangle.

Each class record is \([i,n_0,m]\). It gives \(X+Y\sqrt D=\alpha_i\epsilon^{n_0+jm}\) for \(j\ge0\), omitting \(c\le b\). The coefficient is \(\{d_1[X/(kd_1)]^2-1\}/h\). Ordering these values means ordering first \(n\), then \(i\), because every seed lies in the same half-open fundamental interval. The recorded minimum \([i,n]\) is consequently an exact specification even when its decimal expansion is too large to materialize. For example the rectangle \((7,22;17,25)\) already has least coefficient
\[
11635324713917515088936232179362325729487708269377133997780864620779711417101042642342688277916940247.
\]

A second decision certificate verifies the existence outcomes independently of the prime-power lifting procedure. There are 939 explicit small witnesses, 496 additional modular positive witnesses, 243 elementary local contradictions, 2,831 complete orbit exclusions and seven split cases. The accepted generalized-norm computation uses 17,855 seed representatives across the relevant decision rows. The independent finite-cycle tests traverse 98,701 residue states in 18,159 constraints. The literal verifier checks every record.

## Bounded coefficient cross-check and positive inputs

Two further continued-fraction searches independently recover every \(b<c\le10^{100}\). The first uses \(H=2hkc+h+k\) and \(H^2-DZ^2=\delta^2\), since \(H^2-\delta^2=4hk(1+hc)(1+kc)\). The second uses \(X^2-DY^2=r^2\) directly. For positive nonsplit \(L^2-DM^2=s^2\), reduce by \(g=\gcd(L,M)\mid s\), set \(m=(s/g)^2\), and write \(L/g=mA+zC,\ M/g=C\) with \(z^2\equiv D\bmod m\). The primitivity gives \((C,m)=1\) and \((A,C)=1\). The error of \(A/C\) at \((\sqrt D-z)/m\) is \(1/[C^2(L/M+\sqrt D)]<1/(2C^2)\). Thus the regular convergents exhaust every height up to the stated denominator bound. The two searches visited 2,142,964 convergent steps on 11,809 lines and 3,140,401 on 33,201 lines. They agree with the sorted lists obtained directly from the complete exponent cosets.

This gives 4,440 distinct primitive triples. On every triple we checked all \(1\le x\le10^6\), the regular candidate \((c-a-b)/(ab)\) when integral, and all tangents, signed secants and two-torsion translates from the marked points and \((0,1)\), repeating whenever a new positive integral input appears. Every survivor of the modular search underwent an exact integer square-root check. The 4,440 curves gave 3,350 lists of two inputs, 1,085 of three, four of four and one of five in this search. All five lists of size at least four were then independently computed at **every** positive input using the effective generalized-Pell fixed-fiber solver.

| Coefficients | Complete positive inputs |
|---|---|
| (1,2,53) | 1, 8, 12, 25, 840 |
| (1,2,149) | 1, 3, 73, 924 |
| (1,4,433) | 2, 3, 107, 18224 |
| (8,19,18419) | 6, 26, 70, 121 |
| (28,85,19153) | 2, 3, 8, 231194 |

There are 40 of the classified models with \(c\le 10^4\). A separate unrestricted run completed all 227 square-class rows on all 40. Exactly 28 curves have two positive inputs, nine have three, two have four and one has five.

The last two coefficient triples are absent from the earlier 457-row source-models.json archive. The last model contains an input of 231,194. All square roots and all unrestricted fixed-fiber class receipts are in the point table. Another 288 explicitly materialized coefficients, each from a family whose minimum exceeds \(10^{100}\), range from 101 to 500 decimal digits. The same positive search gave 224 lists of two and 64 of three. The two searches used respectively 9,531 and 610 precise square checks after sieving, and 190,584 and 12,160 group abscissa evaluations. These bounded input scans leave open further isolated inputs on the other curves.

The bounded data supply a further unbounded constructive consequence. On 407 different rectangles (343 below the first cutoff and 64 more above it) they contain a coefficient for which the regular mark \(x=(c-a-b)/(ab)\) is a proper positive third input. Each such rectangle has infinitely many third coefficients carrying at least three distinct positive inputs. Lift its witnessing Pell exponent by full periods modulo \(h a b (k d_1)^2 T\). This preserves integrality of both divisibilities and the congruence \(c\equiv a+b\pmod{ab}\), while the regular mark grows with \(c\). Its square identity is \((1+ax)(1+bx)=1+cx\).

Run `node verify-degenerate-supported-rectangles.mjs` from this directory, or give `--rows START END` to replay one half-open interval. The all-row entrypoint splits the computation across short-lived processes to bound memory use. The arithmetic source, three tables and point search are local to this directory. The basic Pell engine and full-fiber routines are inherited unchanged from the cited projective-grids and sadowski-special-fibers files.
