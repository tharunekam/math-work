# Consequences for the actual signed center observations

Write s_n=+1 for a black singleton center at time n and −1 for a white center. Write r_n for the same sign observed at time n on the one-black-cell ring of circumference n, with the submitted convention at zero. Let G⁺ be the positive first-wrap agreement set. The two signs add to zero off the agreement set and to 2s_n on it.

Suppose the physical finite gate supplies a periodic majorant of the relevant large circumferences, of period Q and cardinality at most B in a period. With the direct small-ring check there are at most two extra terms, n=0 and n=8. For every positive N,

    |Σ_(n<N) s_n + Σ_(n<N) r_n| ≤ 2[B N/Q + B + 2].

The same bound applies in every translated length-N window. In the entire initial interval on which the exact screen proves only 0 and 8 agree, both exceptions have sign +1 by direct computation. The sum of the two signed partial sums is therefore exactly 4 for every prefix of length at least 9 in that interval.

The sparse hypothesis H2 of the proposed reduction has the quantifier “for every positive integer k”. A periodic B/Q upper bound settles each individual instance k satisfying kB<Q. For example the already archived POSITIVE-2P36.md gives B=47,104 and Q=2^59, hence every k through 12,238,042,465,680. A sufficient threshold is the ceiling of k(B+2)Q/(Q−kB). These are instances for the actual eastern-boundary sum appearing in that submitted source. They leave the full universal quantifier and the signed ring-balance condition open.

For any fixed window length ℓ the set of starts at which the singleton word and the bitwise-complemented ring-diagonal word disagree somewhere has upper Banach density at most ℓB/Q. Indeed each disagreement belongs to one of ℓ translates of the disagreement majorant, with a finite initial correction. Thus the two length-ℓ empirical word distributions on long windows have total variation distance at most ℓB/Q in the limit superior, even when neither distribution converges. At least one entire stretch of ceil(Q/B)−1 consecutive circumferences is outside the periodic majorant and this stretch repeats every Q sites. These conclusions concern the relationship between the two actual binary sequences and require no individual balance assumption.
