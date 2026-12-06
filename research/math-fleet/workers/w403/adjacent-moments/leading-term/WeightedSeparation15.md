# Minimum exponent 15 with unrestricted gaps

Let \(S,T\) be finite sets of positive exponents. Define
\[
W_d(U)=\sum_{I\subseteq U} d^{\overline{|I|}} 2^{\sum_{i\in I}i}.
\]
For odd \(c=|S|\le 13{,}333{,}335\) and odd \(3\le n=|T|\le13{,}333{,}333\),
\[
\min T\ge 15 \quad\Longrightarrow\quad W_1(S)\ne W_3(T).
\]
All maximum exponents and all gaps in both supports are unrestricted. In the catalog statement the exponents are \(i+1\), so this covers \(\min t\ge14\) without using adjacency. The original reduction to the odd adjacent-support question is due to @kamijyojapan.

The lower bound for minimum exponent 16 already appeared in [WeightedSeparation16.md](WeightedSeparation16.md). For the new layer set \(R=15\). The least powers of two dividing \(W_1(S)-1\) and \(W_3(T)-1\) force a common minimum exponent in any putative equality. The leading product bound and the exact dyadic factorial grid of [WeightedSeparation21.md](WeightedSeparation21.md) reduce the problem to 7,884 smaller-order neighborhoods, 12,411 neighbor pairs and 2,275 unordered pairs eligible at \(R=15\). Excluding impossible orientations as in that proof gives exactly 2,978 ordered pairs \((c,n)\).

At each exponent the two odd moment coefficients force the parity of the next pair of support bits. An admissible completion must also satisfy the normalized real moment bounds. [WeightedSeparation16.md](WeightedSeparation16.md) derives the interval constraints used by the shared-prefix implementation, including all contributions beyond the current height. An empty frontier at a finite height therefore excludes all completions, even those with a later maximum exponent.

A first run to height 14,000 eliminates 2,932 pairs and retains 46. Its exact node count is 39,650,542. The earlier unshared-window implementation, with different rounding precision and a height budget of 16,200, independently eliminates those same 2,932 at exactly the same last occupied exponents. Both deeper shared-window runs eliminate all 46 residual pairs. The second one uses more guard bits and more factorial-head bits. Every one of the 2,978 last occupied exponents agrees between the two complete replays. The largest is 85,449 for ordinary and exceptional cardinalities 42,551 and 13,180,957. The completed row searches contain 94,864,425 and 94,872,176 visited prefixes respectively, with maximum frontier width 904. These totals count each row's completed search once. These counts refer to the visited prefix trees and impose no height restriction on the theorem.

The [row table](weighted-separation-15.tsv) records terminal cardinalities, first-stage survival, and both node counts, peak widths and last occupied exponents. The [certificate](weighted-separation-15.json) records the factorial-head precision, exact dyadic guard settings and maximum depth for each group. The [replay](verify_weighted_15.cjs) regenerates the entire factorial grid, validates the directed head bounds and checks every row by exact integer arithmetic.

```sh
node verify_weighted_15.cjs --second-precision
```

This establishes the stated finite cardinality range. The full catalog statement also quantifies over all larger odd cardinalities and over smaller minimum exponents.

For arbitrary odd ordinary cardinality, one can instead bound the *sum* of exceptional exponents. Let \(E=\sum_{i\in T}i\), \(R=\min T\ge15\), \(3\le n\le13{,}333{,}333\) odd, and \(k=13{,}333{,}337\). If \(E\le kR+\binom{k}{2}\), then \(W_1(S)\ne W_3(T)\) for every finite odd ordinary support \(S\). At \(R=15\) this allows \(E\le88{,}889{,}131{,}111{,}171\). The theorem above covers \(|S|<k\). For \(|S|\ge k\), the \(k\) smallest ordinary exponents have sum at least \(kR+\binom{k}{2}\) in any collision. Their term is at least \(k!\,2^E\), whereas the entire exceptional moment is strictly below \((n+2)!\,2^E\). This applies the previously published [exponent-sum argument](ExponentSums.md) at the new threshold.
