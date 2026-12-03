# Independent review of fixed-horizon quantization

Root review, 3 December 2026, of
`../resume-departure/FINITE_HORIZON_QUANTIZATION.md`. The result and its
dependencies remain paper arguments; no Lean verification is asserted.

The theorem is exact divisibility through each fixed relative horizon `LB`
by a dyadic quantum `B/2^min(k,T_L)`. Its quantifier allows `T_L` to depend
on `L`. This distinction is essential: no uniform quantum for all horizons
and no universal terminating horizon follow from the argument.

The bounded-horizon center count implies a fixed finite number of high-coin
multisets at any bounded total. Each such multiset fixes the fractional
binary phase. The remaining choices form a binomial ball, giving the
contradiction for microscopic-step rays of bounded height. The same bound
works above `2A` because high multisets, rather than single centers, are
counted and their multiplicities are bounded by the fixed horizon.

The separation argument compares distinct optimal high multisets whose
sums differ by a positive `o(B)`. The signed masks are strictly smaller
than the macroscopic entries and have bounded normalized total, so the
last failed augmentation satisfies the omission and size conditions of
the rank-step argument. The resulting microscopic-grid ray contradicts
the preceding count. Splitting an optimum into macroscopic and microscopic
entries preserves optimality of each submultiset. Positivity ensures the
sum difference used in separation is nonzero.

The key phase correction is the exact identity
`y-d = N+O+(tD-x)` when `O=x-d` and `y=N+tD`. Choosing `tD` to be a multiple
of the old coarse quantum makes the last summand a known bounded-rank
coarse-grid total regardless of the phase of the current start `N`.
Thus both adjacent ranks are bounded and the new optimum has a microscopic
entry. Fractional transfer either produces an immediately contradictory
microscopic step or strictly lowers the bounded integer height. Only
finitely many such strict drops are possible.

Finally, the finite number of high coins at a fixed horizon permits a
subsequence with a first diverging dyadic valuation deficit. The preceding
argument rules out that first microscopic phase. This yields exact
quantization at the fixed horizon. It does not prove that any finite
normalized model has no infinite extension, and therefore does not solve
the original problem. No concrete gap was found in the reviewed argument.
