# A necessary complexity bound for the eastern observations of a periodic center

Assume the actual singleton center repeats with period `p>0` from time
`T`. Let `b_0,…,b_(p−1)` be that period word in the phase starting at
`T`. In epoch `r` record `V(r)`, the ordered tuple of eastern site `1`
bits `x(T+rp+h,1)` at the phases `0≤h<p` where `b_h=0`. Let `P_V(n)`
count distinct length-`n` factors of this sequence over the finite
alphabet of tuples. The following bounds concern these epoch symbols.

At every time in the tail the update gives

    x(s,−1) = x(s+1,0) xor (x(s,0) or x(s,1)).

The known center word and `V` therefore give the first western bit at
each time: an eastern input is needed only at a white center. A length-`w`
interval of that western trace and the center trace determines the
initial spatial snapshot on `[-w,0]`. Indeed the cell at depth `m+1`
at time `s` is determined by the cells at depth `m` at times `s,s+1`
and the cell at depth `m−1` at `s`. Induct on depth, shortening the
available time interval by one at each step. Equivalently, use the
kit's `Rule30ClockNearSquares.agree` with fixed pair `−1,0` and `d=w−1`.

For `n≥1` put `w=(n−1)p+1`. Every age `s≥T` has a unique expression
`s=T+rp+h` with `0≤h<p`. Since `h+w≤np`, the `n` symbols
`V(r),…,V(r+n−1)` cover the requisite `w` samples from this starting
phase, including when `h=p−1`. Two starts with matching phase and
matching symbols thus have identical western snapshots. Counting
the at most `T` earlier ages separately yields

    H(w) ≤ T + p P_V(n),      w=(n−1)p+1.

This uses the kit convention that the word for width `w` contains the
`w+1` cells at `0,−1,…,−w`. More generally the same upper bound holds
whenever `w+p−1≤np`. The sponsor's `vocabulary_lower` gives
`w+floor(6w/59)+1≤H(w)` for all `w`. Its `vocabulary_cofinal` gives
`117w≤100H(w)+C` for arbitrarily large `w`, for a fixed `C`. In the
second inequality take `n=ceil((w+p−1)/p)`, so `np=w+O(p)`. It follows
that

    liminf P_V(n)/n ≥ 65/59,       limsup P_V(n)/n ≥ 117/100.

The first-start form also follows directly from the sponsor's
`fresh_initial_segment`. Fix `K≥0`, use the width `w=pn`, and apply
that theorem at offset `T+pK`. If two `n`-epoch factors starting at
`i<j≤n+K` were equal, the reconstruction above with the aligned phase
`h=0` would equate the snapshots at `T+pi` and `T+pj≤w+T+pK`. The
theorem excludes this for every sufficiently large `n`. Thus the
first `n+K+1` such factors are pairwise distinct eventually. This
version records positions as well as counts. The all-past Hamming
result gives another derivation; its full multiplicity is unnecessary.

In particular a quasi-Sturmian epoch sequence, whose complexity is
eventually `n+constant`, cannot accompany a periodic singleton center.
Changing or deleting a fixed finite prefix only affects factor counts
by a bounded additive amount. To exclude a proposed periodic boundary
by this criterion it would suffice to prove a violating complexity
upper bound for the actually driven eastern half at that onset, for
example a lower asymptotic ratio strictly below `65/59` or an upper
ratio strictly below `117/100`. The complexity of that genuine eastern
orbit remains unknown. No such bound for every periodic input follows
from the present argument. For several white phases the symbols are
tuples; ungrouped binary visible words have a different length scale.

All kit citations refer to `WolframInstitute/Rule30PrizeKit`, commit
`9cf48d591785a51168f591c763de379ae7bb22b6`. `Rule30HorizontalVocabulary`
(`b72ee86093018476cbdf3ba3ddc19368a849e991`) contains `vocabulary_lower`
at line 1887, `vocabulary_cofinal` at 1896 and `fresh_initial_segment`
near 1901. `Rule30ClockNearSquares` (`8c2af927fc1688afc0c35716bdaf06ea4b6d8c16`)
contains fixed-pair reconstruction at line 158 and characteristic Sturmian
and sliding-block exclusions under an alternating clock at lines 453–545.
`Rule30ZeroWallDiagonals` (`f91b3cd19a14ddd86cced56b6e0afcdda13e2364`)
already proves unbounded additive factor-complexity excess for the
alternating constrained free word and its `Theta` representation at
lines 1228–1237. The quantitative all-period epoch bounds here are a
counting consequence of the existing horizontal-vocabulary estimates.

There is a finite-prefix version of the lower bound. The exact sponsor
`vocabulary_sample` provides `S=w+floor(6w/59)+1` distinct western
snapshots at ages at most `L=w+8 floor(6w/59)`. If the proposed period
holds from T up through L+w, the masked reconstruction applies to every
sample starting at or after T. At most T of the sample ages precede T.
For L≥T, let C be the number of distinct length-n epoch words beginning
at indices 0 through floor((L−T)/p), with w=(n−1)p+1. Every post-T
sample has one of p phases and one of these C words. Hence
`p C ≥ S−T`. The epoch word may be read past L+w to finish its last
epoch by using the fixed list of proposed white phases; those extra bits
are not used in reconstructing a sample. Under an infinite periodicity
assumption no endpoint convention is needed. This is a finite certificate:
a candidate whose *actual periodically driven eastern half* realizes too
few such factors cannot agree with the singleton center throughout that
whole interval. It is not an upper bound for the eastern dynamics.

For a reproducible example, take the singleton at age T=7 and test the
candidate center 01 from that age. The program reads the actual orbit
only through age 7. Afterward it evolves the positive half with the
candidate boundary, independently by sets and packed bits. With n=64,
w=127 the sponsor guarantees 140 distinct snapshots by age 223.
The 109 possible epoch starts supply just 35 distinct visible factors.
At most 7+2·35=77 snapshots could then be accounted for, so this
boundary cannot persist through age 350. This conservative certificate
illustrates the transfer using the eastern half; direct center evolution
can detect this particular failed candidate much earlier. The example
excludes neither other onsets nor unrelated proposed periods.

**An eastern-only sufficient condition for the root.** For each N and
positive p, sample just the finite candidate word
w=(c(N),...,c(N+p−1)) and the true strictly eastern half at N. Starting
there, drive the positive half by the periodic repetition of w, irrespective
of what the actual center does after the sample. This uniquely defines an
infinite visible-epoch sequence without assuming a periodic center. If
the candidate were correct, elementary forward induction identifies this
driven sequence with the actual V. Consequently, if for each N,p one
can find a fixed K and arbitrarily large n for which two of the first
n+K+1 aligned n-epoch factors of the independently driven sequence
coincide, the full center is nonperiodic. One sufficient way to obtain the
collisions is P(n)≤n+K for infinitely many n. Alternatively the quantitative
bounds above give stronger numerical sufficient conditions. There is no
proof here that all these periodically driven eastern sequences have the
required collisions; they need not be chosen on the basis of a hypothetical
future western row.
