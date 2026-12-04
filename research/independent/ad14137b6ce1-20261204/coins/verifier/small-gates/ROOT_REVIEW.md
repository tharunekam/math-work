# Independent review of the smaller height-three certificates

These files replace expensive positional enumeration by two exact sliding-bin
arguments. They preserve the original paper corridor bounds. They are not
Lean root-checker receipts.

For a finite center set X and a bin of d consecutive integer sites, write b
for the maximum residual-window coverage weight in the bin. Every center
appears in exactly d bins. A pair at positive gap g<d appears in exactly d−g
bins. The established global difference bound permits at most two such pairs
at each positive gap. These identities apply before any numerical choices.

The uniform-price version bounds the occupancy reward by maximizing
mbk−pk(k−1)/2 over integers k≥0. The per-gap version assigns a nonnegative
integer price to each allowed positive gap. Translating the first center of
a nonempty bin to zero puts every local pattern in [0,d−1]. All pair gaps
are allowed and no gap occurs more than twice. An exhaustive enumeration of
this finite larger family gives a minimum pair-price f(k) at each size k.
Consequently the reward is at most max(0,max_k(mbk−f(k))). Summing bins gives
the inequality recorded in GEOMETRY_PRICES.md. A strict reverse inequality
excludes full coverage.

The root replay uses a separate clique construction: it precomputes the
allowed-gap adjacency graph, extends complete levels of increasing tuples,
and recomputes the full pair multiplicity counter for each extension. Every
admissible pattern containing zero is generated because deleting its largest
point leaves an admissible predecessor. Each tuple has only that predecessor,
so no duplicate or omitted orientation changes the minima. Reaching an empty
next level certifies that no larger pattern exists.

The weight replay constructs all binary residuals using zero, one or two
powers, allowing equal powers. It sweeps their exact interval events to form
constant-weight runs. For each positive level it expands the runs by d−1 on
the left and merges the resulting closed integer intervals. This gives the
sliding maximum histogram directly, independently of the author's gap-length
formula.

The four per-gap rows at stages 16,17,18,19 have respectively 132,522,522,1176
relative nonempty patterns. Their exact coverage numerators are strictly
below m d W by 4,004,864; 10,148,864; 13,772,288; and 26,317,824. All pattern
counts, minimum prices, histogram charges and pair charges agree between
the independent implementations. All 41 archived suffix bounds survive.
In particular the new stage-16 room is
4127341315111/35184372088832, approximately 0.11730610.

The earlier uniform-price packet and its independent replay also remain
valid. The combined per-gap packet uses its rows from stage 20 onward and
replaces stages 16–19. These are different valid replacement ledgers; only
preservation of the originally consumed room bounds is needed. The largest
remaining historical positional search is at stage 15, with 80,620 nodes.

Frozen receipts and independent source hashes are in
shifted-height-three-root-audit.json and geometry-height-three-root-audit.json.
The remaining formal obligation is to bind these finite data to Lean proofs
of enumeration completeness, event envelopes and the global bin aggregation.
