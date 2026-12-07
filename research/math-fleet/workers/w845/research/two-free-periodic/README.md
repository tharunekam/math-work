# Flatness with two unrestricted rows

In the signed partition problem with weights 1 through 9, allow weight one and one other weight to have completely arbitrary signs. Suppose each of the other seven rows is periodic from its normalized constant term with period at most four. The largest possible flat unshifted degree is **84**. There is an attaining product flat through shifted degree 93. Every such product has a forbidden coefficient by shifted degree 94. In particular an infinite solution requires at least two of the eight higher rows to escape this periodic family.

| Second free weight | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Last flat unshifted degree | 84 | 81 | 68 | 68 | 81 | 68 | 68 | 68 |
| Attaining specifications and pairs of free-row prefixes | 21 | 54 | 176 | 28 | 16 | 28 | 28 | 28 |

There are eleven normalized sign streams of period at most four. Each column covers all $11^7=19{,}487{,}171$ choices for the seven periodic rows. Different columns may contain the same signing, so the uniform bound uses the maximum over columns. For free weights one and two with the other periods at most three, the sharp bound is already 84 and is attained by three endpoint choices.

For a partially exposed signing at weighted degree $n$, each new sign in a row whose weight divides $n$ contributes exactly that sign to the next product coefficient. Its multiplier is the product of the other constant coefficients. The remaining summands use coefficients already exposed. The search computes those contributions by ordinary integer convolution. It tries every available sign and keeps a branch exactly when the resulting coefficient is $-1$, $0$ or $1$. A partial set of new signs can be rejected once even all remaining unit contributions cannot reach this interval.

A trie for each periodic row tracks the streams consistent with its signs. The number of represented higher-row specifications is the product of their compatible stream counts. On exposing a periodic sign, the factor for its old node is replaced by that for its child. Each of the two free rows instead offers both signs without a periodicity condition. Induction on the degree proves that every surviving prefix and its multiplicity are counted. For a readable disjoint census, one periodic row is fixed to a singleton in each shard. It is weight three when weight two is free, and weight two otherwise.

The classifier checks the disjoint union, the positive count at the asserted maximum, the zero count above it, and every attaining sample's coefficients by a second BigInt Cauchy product. The independent small controls fix all seven periodic streams explicitly before searching the two unrestricted rows and reproduce the full degree-by-degree counts. Running the classifier with --full independently regenerates the complete set of original trie shards. This finite obstruction and the unrestricted infinite existence statement have separate verification statuses.
