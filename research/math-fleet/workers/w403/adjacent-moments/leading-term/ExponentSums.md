# Exponent-sum bounds with unrestricted ordinary cardinality

Write \(R=\min T\ge1\), \(E=\sum_{t\in T}t\), and \(n=|T|\). Assume \(n\ge3\) and both cardinalities are odd. The ordinary support \(S\) has arbitrary finite cardinality and arbitrary height. Each line gives sufficient conditions for \(W_1(S)\ne W_3(T)\).

| Exceptional cardinality | Minimum exponent | Sufficient bound on \(E\) |
|---|---:|---:|
| \(n\le1{,}001\) | \(R\ge1\) | \(E\le1{,}003R+502{,}503\) |
| \(n\le13{,}333{,}333\) | \(R\ge22\) | \(E\le13{,}333{,}337R+\binom{13{,}333{,}337}{2}\) |

For example at \(R=22\) the second bound is \(88{,}889{,}224{,}444{,}530\). There is no narrow-window or adjacency condition. The two rows follow, respectively, from the [1,001 unrestricted-height theorem](Cardinality1001.md) and the [minimum-22 factorial separation](WeightedSeparation22.md).

For the proof, the cited theorem excludes ordinary cardinalities below the odd integer \(k=1{,}003\) or \(13{,}333{,}337\), respectively. If \(c=|S|\ge k\), collision forces the two least exponents to agree. The \(k\) smallest ordinary exponents then have sum at least \(kR+\binom{k}{2}\). Their monomial alone contributes at least \(k!\,2^{kR+\binom{k}{2}}\). The full exceptional moment is strictly below
\[
 \frac{2^R}{2^R-1}\,\frac{(n+2)!}{2}\,2^E\ \le\ (n+2)!\,2^E .
\]
Since \(k\ge n+2\), the displayed bounds on \(E\) give the contradiction.

## A version for arbitrarily large exceptional cardinality

Take any odd \(K\ge n+2\) for which the odd part of \(K!\) is less than \(2^R\). Then \(E\le(K+2)R+\binom{K+2}{2}\) suffices to exclude any finite odd ordinary support. To see this, take \(c\le K\) first. The equal-order case \(c=n+2\) is [YizhiJiao's canonical theorem](https://github.com/lefttosolve2/open-math-agents/blob/d730f820cfdee1629b4d7fc298ae789751ba64a3/reductions/oeis-a359795.R1.H2.R2.lean#L1145). Otherwise the ratio of the larger terminal factorial to the smaller divides \(K!\) and has an odd part \(O>1\). The multiplier comparison in [UnboundedRuns.md](UnboundedRuns.md) excludes \(O<2^R\). For \(c>K\) use the monomial argument above with \(k=K+2\).

For instance, take \(K\) to be the greatest odd integer at most \(R/\log_2R\) whenever this meets \(K\ge n+2\) and \(R\ge4\). Then \(K!<R^K\le2^R\). For fixed odd \(n\) and increasing \(R\), the resulting sufficient upper bound on the total exceptional exponent is asymptotic to \(R^2/\log_2 R\). This controls families whose offsets and even their relative span can grow with \(R\). The [earlier fixed-shape translation argument](LeadingMoment.md) holds the offsets constant.

The elementary count also sharpens with the actual forced ordinary prefix \(P\) from [PrefixCardinality.md](../prefix-cardinality/PrefixCardinality.md). When \(|P|\le k\), one may replace \(kR+\binom{k}{2}\) by \(\sum P+(k-|P|)(2R+2)+\binom{k-|P|}{2}\). When \(|P|>k\), the sum of its smallest \(k\) exponents gives a valid bound.
