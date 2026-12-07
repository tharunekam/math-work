# Seventeen exceptional marks at unrestricted exponent heights

Let \(T\) be any set of 17 distinct positive integer exponents. For every finite \(S\) of odd cardinality at most \(13{,}333{,}335\),
\[
                         W_1(S)\ne W_3(T).
\]
Here \(W_d(U)=\sum_{I\subseteq U}(d)_{|I|}2^{\sum I}\), with a rising factorial. The assertion covers every shape of \(T\), including arbitrarily large minima, gaps and maxima. The [2,001 census](../leading-term/Cardinality2001.md) covers the lower ordinary orders. The calculation below covers all remaining odd ordinary orders.

## Complete independent traversals

Both traversals retain 521,034 ordinary-order and dyadic-phase pairs after their outward leading interval tests. The directed scaled-factor implementation visits 111,661,540 prefix nodes and leaves 85 prefixes at bit 60. The independently normalized implementation visits 111,661,512 nodes and leaves 32 prefixes at bit 62. Every remaining prefix is recorded as an exact decimal integer.

The two traversals use the binary moment decoder, real complement intervals and mandatory distant-mark estimate established in [the fifteen-mark proof](AllHeightFifteen.md). Their different modular representations and rounding schemes preserve all finite unbounded-height completions. They use the shared sources linked there, with argument `17`.

## Exact completion of both frontiers

The Python continuation reconstructs every one of the 117 recorded states directly from the root. It uses arbitrary-size integers, 280-bit factorial enclosures, 31 ordinary scaled rows and direct moments modulo \(2^{181}\). The final depth limit is 180. The first neglected modular contribution requires at least 31 distinct positive exponents, whose sum already exceeds 181. The last retained ordinary scaled row is below one unit at the smallest listed ordinary order. The original outward rounding allowance of \(4\cdot180\) remains in every real comparison.

For each possible continuation, the full-product size bound forces an unseen exceptional mark beyond precision plus four. The other unused marks receive the maximum reciprocal mass of the first available distinct positions. This yields the exact integer upper tail \(U-\lfloor U/2^{r-1}\rfloor+1\) for \(r\) remaining marks. The ordinary tail remains unrestricted.

At every listed residual, the exact center \(c=(n+2)!2^{-k-1}\) satisfies \(c(m-1)>m\) and \(c(n+2)<2(n+1)\). Thus any feasible factorial mantissa lies strictly between 1 and 2. This fixes its dyadic normalization uniquely when the continuation reconstructs the factorial at a higher precision. Both inequalities are checked by exact integers in the continuation source.

All 117 initial prefixes close in 645 continuation nodes. The deepest tested bit is 68, and the resulting live frontier is empty. Every discard uses an exact necessary condition for a full finite collision. This proves the asserted all-height exclusion.

The statement still bounds the ordinary cardinality. The original registered H1 quantifies over all odd cardinalities on both sides and requires an adjacent pair in the exceptional support. The present theorem proves its entire 17-mark exceptional slice within the stated ordinary range, and also covers shapes without that pair.

The weighted-subset framework and original problem retain the attributions to @RoaringRagnar and @kamijyojapan. The lower-order canonical results of @jknollm and @YizhiJiao enter through the cited base census.

[Primary frontier](seventeen-primary.txt) · [Independent frontier](seventeen-replay.txt) · [Exact completion source](complete_order_17.py) · [Completion receipt](order-17-continuation.json).
