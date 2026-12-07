# Counting globally rare lengths outside a retained base spectrum

Let \(B\subseteq A\) be finite planar sets with \(h=|B|\ge2\), \(n=|A|\) and \(k=n-h\). Write \(X=D(A)\setminus D(B)\) for the ordinary positive lengths absent from the base. Let \(T\subseteq X\) be those occurring at most \(n\) times among the unordered pairs of the entire set \(A\). Then
\[
 (n+1)|X|\ \le\ n|T|+kh+\binom k2. \tag{1}
\]
Every member of \(X\) costs at least one pair, and every member of \(X\setminus T\) costs at least \(n\) additional pairs. All these charges use pairs with an endpoint in \(A\setminus B\). This proves (1) for any finite metric configuration.

For the Euclidean result, \(M=M(B)\) is the maximum number of disjoint two-cycles of a single line reflection on sites of \(B\), counting only pairs both of whose members lie in \(B\). Let \(d\) be the transcendence degree of the field of squared Euclidean distances of \(A\) over that of \(B\). The earlier sharp all-origin field-rank bound, in RelativeSimilarityCapacity.arbitrary_base, gives
\[
 d\ge2r \Longrightarrow |X|\ge rh+\binom r2,\qquad
 d\ge2r+1 \Longrightarrow |X|\ge (r+1)h+\binom{r+1}2-M.
\]
Combining with (1) counts *new globally rare lengths*. The right side of (1) involves their actual number \(|T|\). No old rare base length enters the bound.

In particular, for a positive-density base, \(h/n\to\delta>0\), \(M/n\to\mu\), and \(|T|/n\to\rho\), any infinite subsequence with \(d\ge1\) has
\[
       \delta^2+2\delta-2\mu \ \le\ 1+2\rho.
\]
When the ambient rare count is \(o(n)\) and the base has \(M=o(n)\), every limiting base density \(\delta>\sqrt2-1\) forces eventual equality of the two transcendence degrees, i.e. the ambient squared distances are all algebraic over the base distance field. If the base can have \(M\) as large as \(h/2\), the corresponding sufficient density becomes \((\sqrt5-1)/2\). Strict inequalities matter at the density thresholds.

With just one additional site, all fresh lengths are rare: each of their edges is incident with the added site, hence there are at most \(h\) for one length. At rank increment one there are at least \(h-M\) new rare lengths, attained for every \(h\ge2\). Take the collinear base with abscissas \(1,2,4,\ldots,2^{h-1}\), and the observer \((3/2,\sqrt t)\) with transcendental \(t>0\). The unordered pair sums of distinct powers of two are distinct, so \(M=1\). Every squared spoke equals \(t+(x-3/2)^2\), outside the rational base field. The spokes at \(1,2\) agree and no other two do, yielding exactly \(h-1\) new globally rare lengths.

Lean sources FreshDistanceBudget.lean and IntrinsicFreshRarity.lean connect the pair count to the original OMA unordered multiplicities and physical squared-distance rank. The linear and asymptotic statements in this note are algebraic consequences of their displayed finite inequalities. The checks for the conventional powers-of-two family are separate from the kernel grade.
