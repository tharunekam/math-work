# A factorial bound from the complete ordinary low prefix

## A necessary condition for every collision

Let \(S,T\) be finite sets of positive weight exponents. In the catalog notation the exponents are the support indices plus one. Write \(Q_d\) for the rising-factorial moment and \(n=|T|\), \(c=|S|\). For any \(R\ge0\) with \(e\ge R\) for all \(e\in T\), put

\[
 M=2^R,\quad k=2R+2,\quad
 P=\{j<k:\operatorname{bit}_j(3\textstyle\sum_{e\in T}2^e)=1\}.
\]

If \(Q_1(S)=Q_3(T)\), let \(m=|P|\) and \(h=c-m\). Then \(m\le c\), and

\[
 \boxed{\quad
 (M-1)c!\;2^{\,\sum P+kh+\binom h2}
 < M\frac{(n+2)!}{2}\;2^{\,\sum T}.
 \quad}
\]

The admissibility test uses \(T\), \(R\), and \(c\). It applies to ordinary supports of arbitrary height and both parities, with no width restriction on \(T\).

The proven first-order precision for distinct dyadic weights gives

\[
 \sum_{s\in S}2^s\equiv3\sum_{t\in T}2^t
     \pmod{2^{2R+2}}.
\]

Indeed equality first forces every ordinary exponent to be at least \(R\). For odd \(d\), distinct dyadic weights of this size make the degree-two and higher terms divisible by \(2^{2R+2}\). Thus \(S\cap[0,k)=P\), exactly. The remaining \(h\) distinct ordinary exponents have sum at least \(kh+\binom h2\). Their minimal realization is the consecutive list \(k,k+1,\ldots,k+h-1\).

The ordinary full-subset monomial is bounded below by \(c!\) times the product of these forced weights. The standard leading-moment estimate gives \((M-1)Q_3(T)<M(n+2)!2^{\sum T}/2\). Together these inequalities prove the assertion. In particular the strict inequality is appropriate even when the two compared integer products agree.

The independent native bridge constructs the exact low list from the exceptional mask, proves that it equals the filtered ordinary support, proves the triangular lower bound on the remaining sum, and transports the result back to the literal catalog powerset sums. Its current status is kernel pending.

## Two adjacent runs separated by a single absent exponent

Assume the exceptional support is

\[
 T=\{R,\ldots,R+a-1\}\cup\{R+a+1,\ldots,R+a+b\},
 \qquad a\ge2,\quad b\ge1 .
\]

Write \(n=a+b\). Assume \(n\ge5\) is odd and \(R\ge n+1\), so the support lies in \([R,2R)\). Then \(Q_1(S)\ne Q_3(T)\) for every odd-cardinality ordinary support \(S\). The lengths of both runs are unrestricted.

In units of \(2^R\), the exceptional mask is

\[
 U=2^{a+b+1}-2^a-1.
\]

The set bits of \(3U\) are

\[
 \{0\}\cup[2,a-1]\cup[a+2,a+b]\cup\{a+b+2\},
\]

where an interval with its lower endpoint above its upper endpoint is empty. Summing the corresponding powers of two proves this identity directly. All represented absolute exponents are less than \(k\), since \(R+a+b+2<2R+2\). Hence the displayed list, shifted by \(R\), is the forced set \(P\).

The relative list has \(n-1\) marks. Its offset sum exceeds the exceptional offset sum by precisely \(b\). In absolute exponents,

\[
 |P|=n-1,\qquad \sum P = \sum T-R+b .
\]

Since \(n\) and \(c\) are odd, a hypothetical collision would need \(c\ge n\), and at least one extra ordinary exponent would be at least \(2R+2\). Its ordinary exponent sum would therefore be at least

\[
 \sum T+R+b+2 \ \ge\ \sum T+n .
\]

The ordinary leading monomial is consequently at least \(n!2^n2^{\sum T}\). For all \(n\ge5\),

\[
 2(n+1)(n+2)\le3\cdot2^n.
\]

This inequality follows at \(n=5\) by direct evaluation and at \(n+1\) from \(n+3\le2(n+1)\). Together with \(M\ge4\), it contradicts the boxed comparison. This proves the exclusion.

The same family is excluded for \(S\) of either parity when the sole alternative \(S=P\) is treated separately. The leading upper bound for \(Q_1(P)\) is at most \(M/(M-1)\) times \((n-1)!\,2^{\sum T-R+b}\), whereas \(Q_3(T)\) exceeds its \((n+2)!2^{\sum T}/2\) monomial. The former is smaller since \(R>b\), \(M\ge4\), and \(n\ge5\). For every other completion there is at least one high exponent and the previous comparison applies.

## An exact next-exponent refinement

Define \(v=3\) when \(a=2\), \(v=5\) when \(a=3\), and \(v=4\) when \(a\ge4\). A hypothetical nonempty continuation of \(P\) must start exactly at exponent \(2R+v\).

For relative weights \(2^j\), let \(u_T=\sum_{j\in T-R}4^j\) and \(u_P=\sum_{j\in P-R}4^j\). The second-order coefficient difference between \(Q_3(T)\) and \(Q_1(P)\) is

\[
 D=12e_2(T-R)-2e_2(P-R)=u_P-6u_T-3U^2.
\]

Here \(e_2\) acts on the relative dyadic weights. The three possible valuations follow from these exact residues.

| First-run length | Modulus | \(u_P\) | \(u_T\) | \(U^2\) | \(D\) residue |
|---|---:|---:|---:|---:|---:|
| \(a=2\) | 16 | 1 | 5 | 9 | 8 |
| \(a=3\) | 64 | 17 | 21 | 17 | 32 |
| \(a\ge4\) | 32 | 17 | 21 | 1 | 16 |

The linear contributions agree. Every contribution of relative degree at least three has absolute valuation at least \(3R\), and \(R\ge n+1\ge6>v\). Thus the nonzero positive residual has exact valuation \(2R+v\). The next ordinary exponent must equal that valuation, from oddness of the ordinary second row. The sign of the degree-two coefficient alone does not enter this argument.

## Several disjoint one-hole pairs

More generally suppose \(T\subseteq[R,2R)\) has odd size \(n\ge5\), every maximal run has length at least two, and exactly \(d\ge1\) gaps have one absent exponent. Assume these one-hole gaps form disjoint pairs of runs, meaning no run is incident to two one-hole gaps. All other gaps have at least two absent exponents.

For a long run of length \(l\) beginning at \(u\), multiplication of its mask by three preserves its count and adds \(l\) to its exponent sum. For each one-hole pair beginning at \(U_j\) with lengths \(a_j,b_j\), the preceding calculation loses one mark and changes the exponent sum by \(-U_j+b_j\). Its final expanded bit has the same location as the ordinary expansion of its right run, since \(b_j\ge2\). Thus all these block expansions are disjoint, including at boundaries. The entire expanded mask lies below \(2R+2\).

Consequently

\[
 |P|=n-d,\qquad
 \sum P-\sum T = n-\sum_{j=1}^d(U_j+a_j).
\]

If \(c\ge n\), there must be at least \(d\) additional ordinary marks at exponents at least \(2R+2\). Hence

\[
 \sum S-\sum T
 \ge n+\sum_{j=1}^d(2R+2-U_j-a_j)\ge n.
\]

The factorial comparison again excludes equality. For \(d=1\), oddness of \(c,n\) already forces \(c\ge n\), so every odd ordinary support is excluded. For \(d\ge2\), any remaining odd collision would have \(c\le n-2\). The proof covers arbitrarily many runs and unbounded lengths. The one-hole defects here lie outside the earlier weak-separation hypothesis.

## Relation to the registered reduction

The proposed H1 for supports outside every narrow window and H2 for remaining narrow supports both use the boxed necessary condition at every admissible lower exponent \(R\). H2 also requires at least five exceptional marks and an occurrence of \(1101\). Every actual collision would satisfy these premises. The two-run and disjoint-pair exclusions show concrete infinite families removed by the additional condition, including cases that satisfy the earlier \(1101\) residual. The profile \(T=\{7,8,9,11,13\}\) with ordinary cardinality \(3\) satisfies the mask inequalities for every admissible \(R\). This is a surviving numerical profile, without a claim of equality.

The target and its earlier reductions retain the public credits to @kamijyojapan, @RoaringRagnar, @jknollm, and @YizhiJiao. The latter's prior initial-adjacent triple theorem is used for attribution and is kept distinct from the arbitrary-cardinality families above.

The [standalone exact verifier](verify_prefix_budget.js) checks 825 translated two-run profiles and 12,606 odd ordinary cardinalities, including the next-exponent valuation in each profile. It also checks 1,818 disjoint-pair support profiles and 5,454 larger-cardinality comparisons. The universal claims follow from the arguments above. The exact registered reduction and native Lean bridge are drafts until the pinned checker succeeds.
