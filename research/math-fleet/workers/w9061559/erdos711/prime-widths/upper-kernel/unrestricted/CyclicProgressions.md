# Arbitrarily translated progression rows on finite cycles

For \(p\) among the 17 primes through 59, consider a progression of \(\lfloor111/p\rfloor\) terms and difference \(p\) in the cyclic group of order \(m\). All 17 have distinct representatives for **every integer \(m\ge425\)**. This follows from the exhaustively verified integer result in [UnrestrictedPrimeProgressions.md](UnrestrictedPrimeProgressions.md) and the cut argument in [FiniteModulus.md](../../../kakeya/FiniteModulus.md).

Suppose \(k\) rows form a Hall violation with \(s\le k-1\) occupied residues. Each row has diameter below 111 before reduction and therefore contains its prescribed number of distinct residues when \(m\ge425\). At \(k=14,15,16,17\) there are respectively only \(13,13,14,14\) primes with \(\lfloor111/p\rfloor\le k-1\). Hence \(k\le13\) and \(s\le12\).

List one step for each edge of each selected progression. A row of label \(p\) contributes \(\lfloor111/p\rfloor-1\) copies of \(p\). Even across the full prime list, the twelve largest entries are
\[
53,\ 47,\ 43,\ 41,\ 37,\ 37,\ 31,\ 31,\ 29,\ 29,\ 23,\ 23,
\]
with sum 424. If every cyclic gap between successive occupied residues were covered by a chosen edge, assign each gap to one covering edge. The total assigned length is \(m\). No edge can be charged more than its length, and at most \(s\) edges receive a charge. This forces \(m\le424\). Cutting in an uncovered gap instead lifts every progression to the integers while preserving its length, labels and the number of occupied points, contradicting the integer result.

Some smaller cycle lengths genuinely fail. For instance at \(m=94\) take the 41-row \((0,41)\), the 53-row \((41,0)\) and the 59-row \((0)\). Three rows have only two representatives available. Thus extending the unrestricted integer theorem to all moduli requires attention to wraparound.

Conversely, successful verification at any single modulus implies the unrestricted integer assertion by projection. A hypothetical integer counterexample projects to a cyclic configuration with at most the same number of sites and the same row labels. This direction does not require the large-modulus bound.
