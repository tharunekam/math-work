# Order of the gaps in adjacent factorial moments

Let \(W_d(T)=\sum_{I\subseteq T}d^{\overline{|I|}}2^{\sum I}\) for finite sets of positive exponents. Catalog index \(i\) has exponent \(i+1\). Write \(n=|T|\), \(R=\min T\), and \(K=2R+2\). Assume \(n\ge5\) and \(R\ge2\). For a narrow support \(T\subset[R,2R)\) the latter condition is automatic.

**Narrow theorem.** An odd-cardinality exceptional support in the narrow window has a different moment from every finite odd-cardinality ordinary support if at most **468,747** of the run starts specified below remain unmatched. The number of matched starts, physical carries, runs and elements can all be arbitrarily large. A sharper test given below uses only two counts and the sums of their positions. The window controls the exceptional support only.

**Wide theorem.** Let \(B\subset[R,2R)\) contain \(R\), and append an arbitrary finite set \(H\subset[K,\infty)\). Form the sets \(U,L\) described below from \(B\). If
\[
 |U|-|L|\ge |H|,\qquad \sum_{x\in H}(x+1)\le |L|+\sum U-\sum L,
\]
then \(W_3(B\cup H)\ne W_1(S)\) for every finite \(S\), of either parity. Here \(|B\cup H|\ge5\). The low portion can have no adjacent marks and every required adjacency can occur in the distant portion.

These are sufficient conditions for the open registered inequality. The original problem and its earlier reductions retain the credits to @kamijyojapan, @RoaringRagnar, @jknollm and @YizhiJiao. The earlier bounded-carry, disjoint-pair and periodic-tail results are used or compared below. [Registered statement](https://github.com/lefttosolve2/open-math-agents/blob/44cb3788177094771154eeb2b8628c3b493571fe/reductions/oeis-a359795.R1.H2.R3.lean) · [Earlier run count](../leading-term/UnboundedRuns.md) · [Disjoint pairs and the prefix bound](../prefix-cardinality/PrefixCardinality.md) · [Earlier wide periodic tails](../universal-binary-prefix/WidePeriodicTails.md)

## An exact description of every carry

Write the set as maximal runs of consecutive integers. Cut between runs whenever there are at least two absent positions. Within each resulting component put the starts of its initial singleton runs in \(U\). A component made entirely of singleton runs contributes all its marks to \(U\). In each remaining component let \(a\) be the start of its first run of length at least two, \(E\) its last mark, and put the start of every run after that first long run into \(L\). These later runs can have any positive length. Write \(u=|U|,\ g=|L|\).

For \(A\) finite put \(m(A)=\sum_{t\in A}2^t\). A free singleton at \(e\in U\) gives bits \(e,e+1\) in \(3m(A)\). In a core from \(a\) to \(E\) the only missing positions are \(s-1\) for its later starts \(s\). Thus
\[
 2m(\mathrm{core})=2^{E+2}-2^{a+1}-\sum_{s\in L_\mathrm{core}}2^s .
\]
Adding the original mask removes the existing bits \(a+1\) and each \(s\), and inserts \(E+2\). The removed bits are distinct. Free singletons end their expansions at \(e+1\), and core expansions stop at \(E+2\). These expansions are disjoint, since a core is followed by at least two absent positions and a free singleton by at least one. If \(P\) denotes the positions of the set bits of \(3m(A)\), then for arbitrary finite \(A\)
\[
 |P|=|A|+u-g,\qquad
 \sum P-\sum A=|A|+g+\sum U-\sum L . \tag{1}
\]
In fact \(E-a+1=|\mathrm{core}|+|L_\mathrm{core}|\). The quantity \(g\) counts the later starts in the description above. The different carry count used in the earlier run-count paper counts elementary binary carry operations when all runs are tripled separately. A singleton inside a core can account for two of those operations.

In a collision at minimum exponent \(R\), the ordinary exponents below \(K\) are exactly the bits below \(K\) of \(3m(T)\). This follows from equality modulo \(2^{2R+2}\) and equality of the two minima. For \(T\subset[R,2R)\) all the bits in (1) lie below \(K\). Let \(h\) be the number of remaining ordinary marks and \(c=|S|\). Their distinct exponents have sum at least \(Kh+\binom h2\). If \(c\ge n\) and \(\sum S-\sum T\ge n\), the ordinary leading term is at least \(n!2^{n+\sum T}\), while
\[
 W_3(T)<\frac{2^R}{2^R-1}\frac{(n+2)!}{2}2^{\sum T}.
\]
The former is at least the latter upper bound since \(2^R/(2^R-1)\le4/3\) and \(3\cdot2^n\ge2(n+1)(n+2)\) for \(n\ge5\). [Forced-prefix theorem](../prefix-cardinality/PrefixCardinality.md) · [Leading estimate](../leading-term/LeadingMoment.md)

## Matching starts to later singletons

Match elements \(s\in L\) to distinct \(e\in U\) with \(s<e\), maximizing the number of pairs. Let \(a,b\) be the numbers of unmatched elements of \(L,U\), respectively. Scanning from right to left and paying each start with an available singleton gives a maximum matching. Equivalently, \(a=\max_x(|L\cap[x,\infty)|-|U\cap[x,\infty)|)_+\). To see this, each excess in a suffix needs at least that many unmatched starts; the greedy count increases only at precisely such a new maximum. The proof below works with any admissible matching.

By (1), \(c-n=b-a+h\). Each pair contributes nonnegatively to \(\sum U-\sum L\). Each free unmatched singleton has exponent at least \(R\), each unmatched lost start is below \(2R\), and every additional ordinary exponent is at least \(2R+2\). Hence \(b+2h\ge2a\) implies both \(c\ge n\) and \(\sum S-\sum T\ge n\), which excludes a collision. In particular, \(a=0\) suffices for arbitrary parities. When \(b=0,\ a=1\) and \(n,c\) are odd, the forced prefix has even size and \(h\ge1\); this also excludes every completion.

For example, take any core with \(g\) single-index gaps after its first adjacent pair and follow it with at least \(g-1\) isolated free marks, separated from the core by two missing positions. All run lengths may vary independently, and \(g\) is unbounded. If the total cardinality is odd, every odd ordinary support is excluded. Additional disjoint components are allowed whenever the same matching condition holds.

For a potential collision one therefore has \(b+2h<2a\). In particular \(b<2a,\ c<n+a\). Put \(d=|c-(n+2)|\), \(N=n+a+2\). Since \(c\ge n-a\),
\[
 d\le a+2,\qquad \max(c,n+2)\le N,\qquad R\ge n+g\ge n+a\ge n+d-2 .
\]
The first window inequality counts one distinct missing position for every lost start. Equal terminal orders \(c=n+2\) are excluded by @YizhiJiao's canonical theorem. For different odd orders let \(O\) be the odd part of the ratio of the larger factorial to the smaller. It exceeds one. The normalized leading-term comparisons require \(O\ge2^R\), by separation of different integers from powers of two. The \(d\)-term factorial quotient is divisible by \(d!\), so
\[
 O\le (N/2)^d(d+1).
\]
Consequently a shape is excluded whenever \(4((n+a+2)/4)^{a+2}(a+3)<2^n\). The same argument and integer base estimates in the earlier 468,747 theorem apply word for word to the three displayed order inequalities. For \(n\ge10,000,002\) they give that strict inequality for \(a\le468,747\). The independent ten-million narrow theorem covers the smaller odd \(n\). This proves the narrow theorem with unbounded matched pairs. [Odd-factorial proof and integer constants](../leading-term/UnboundedRuns.md) · [Small-cardinality theorem](../leading-term/NarrowTenMillion.md) · [Canonical equal-order exclusion](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean#L1145)

## A test using the sums of the positions

For narrow \(T\), put \(F=g+\sum U-\sum L\). Let \(H_0\) be the least integer \(h\ge0\) satisfying \(u-g+h\ge0\) and \(F+Kh+\binom h2\ge0\). Both left sides increase with \(h\), and \(H_0\le g\) since every lost start is below \(K\). Every \(h\ge H_0\) is excluded by (1) and the leading estimate. If \(H_0=0\), this concludes the proof directly, of either parity. Otherwise put
\[
 B_0=\max(0,g-u,u-g+H_0-1).
\]
Every remaining candidate has \(|c-n|\le B_0\). Also \(R\ge n+d-2\): for \(c\le n+2\), \(d-2=n-c\le g\), and the narrow window has at least \(g\) holes. For \(c>n+2\), \(h\le g-1\) implies \(c\le n+u-1\); at least \(u-1\) missing positions separate the free singletons. Hence the preceding factorial argument with \(a\) replaced by \(B_0\) applies. In particular \(B_0\le468,747\) is sufficient, independently of the matching and the actual number of runs. These formulas also restrict a remaining candidate to the finite interval \(n+u-g\le c<n+u-g+H_0\).

## Supports beyond the narrow window

For the wide theorem, the tail \(H\) lies above the prefix cutoff and does not affect its forced bits. Apply (1) to \(B\). Its forced mark count is \(|B|+u-g\) and its exponent sum is \(\sum B+|B|+g+\sum U-\sum L\). The two wide hypotheses put these at least at \(n\) and \(\sum T+n\), respectively, where \(T=B\cup H\). The same leading contradiction applies.

For an explicit family of arbitrary cardinality, let \(m\ge5\) be odd, \(R=2m\), and \(B=\{R,R+2,\ldots,R+2(m-1)\}\). Adjoin a distant pair \(\{A,A+1\}\) at any \(2R+2\le A\le(3m^2-m-4)/2\). All adjacencies occur in this pair. Here \(u=m,\ g=0,\ \sum U=3m^2-m\), so the wide test applies. The largest admissible exponent grows quadratically in \(R\).

There is also an exact cutoff version for any \(T\), including positions \(2R,2R+1\). Set \(B=T\cap[R,K)\), \(H=T\setminus B\). Let \(Z\) be the bits of \(3m(B)\) at or above \(K\). There is at most one, at \(K\) or \(K+1\), since \(3m(B)<3\,2^K\). In a putative collision with \(h\) high ordinary bits, the two leading-contradiction conditions follow from
\[
 u+h\ge g+|Z|+|H|,\qquad
 g+\sum U+Kh+\tbinom h2\ge \sum L+\sum Z+\sum_{x\in H}(x+1).
\]
Both sides that involve \(h\) increase with it. For odd ordinary supports one may test with \(h=0\) if the forced prefix size is odd and \(h=1\) otherwise. This follows by subtracting the discarded bits in (1) before comparing against the full \(T\).

The exact replay checks every one of the 524,288 positive odd masks below \(2^{20}\), comparing the run construction directly with the bits of the integer triple. Of these, 260,904 have a singleton inside a core, and 349,526 exercise truncation when the cutoff is varied. It checks the matching and order inequalities for 258,726 odd adjacent masks of cardinality at least five, 128 larger nonperiodic test profiles and 499 distant adjacent-pair examples. The proof supplies the unbounded statements. [Replay source](verify_ordered_runs.cjs) · [Exact output](ordered-runs-check.json)
