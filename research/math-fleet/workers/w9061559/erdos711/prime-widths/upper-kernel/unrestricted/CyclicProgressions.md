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

## A smaller uniform cutoff

In fact every \(m\ge298\) suffices. This uses the positions occupied by a single row, in addition to the total length of the possible covering edges.

Suppose \(m>220\) and \(k\) rows have a deficient union of \(s\le k-1\) sites. As above \(k\le13\) and \(s\le12\). Each participating prime is at least 11 since each smaller row has more than 12 terms. Any two different rows meet in at most one residue. Otherwise the signed differences between two shared residues along the two progressions are nonzero multiples of their respective primes, each of absolute value at most 110. They agree modulo \(m>220\), so they agree as integers. The product of the two primes exceeds 110.

Fix a selected prime \(p\) and let \(h=\lfloor111/p\rfloor\). Its occupied points lie along an arc of length \(L=(h-1)p\) (for \(h=1\), take a single point). The exterior from the end of this arc around to its start has length \(m-L\). Its interior contains at most \(s-h\) occupied sites, so it is subdivided into at most \(s-h+1\) gaps. If every gap is crossed, these exterior gaps must all be covered by edges from other rows. Charging each to one such edge gives
\[
m\le L + B_{k-h}(D\setminus\{p\}),
\]
where \(B_t\) denotes the sum of the largest \(t\) edge lengths, counted with their row multiplicities. This works for every selected \(p\).

Two further counts remove impossible row sets. For any \(\ell\) rows the union has size at least their total number of terms minus \(\binom{\ell}{2}\), since their pairwise intersections have size at most one. It suffices to test the \(\ell\) longest rows. Also the sum over the selected rows of \(\binom{h_p}{2}\) cannot exceed \(\binom{k-1}{2}\), since an unordered pair of distinct sites belongs to at most one row.

The companion script enumerates all \(2^{17}-1\) nonempty subsets of the displayed prime list, uses only these necessary counts, then minimizes the cut bound over the selected rows. For \(k=4,5,6,7,8,9,10\) the respective maxima over the surviving families are \(143,184,217,246,279,290,297\). Every other cardinality is excluded by the counts. Thus a hypothetical cyclic counterexample for \(m\ge298\) has an uncovered gap and lifts to the integers. The integer computation then excludes it. The reported maxima are bounds on a counterexample modulus, not asserted examples.
