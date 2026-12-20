# Two-label quotient chart incidence rigidity at weight 21

Continuation of README.md at fd0ef6bb08f0f03af7ce381f56c98aca45aaa910, using W102's conditional regular ternary translation model. This is a necessary-condition refinement, not an existence or nonexistence result for unrestricted MO 460505. Attribution and original owner unchanged. All hosts here have vector dimension three.

Let R=<s,t> be a two-space containing two short directions, with weights a<=b and W=a+b. Write delta=1 if the pair lies in a common host, else 0. By the preceding budget, W<=21. The number of exclusive hosts through s and t is h_s=1+3a-delta and h_t=1+3b-delta respectively. There are 121 projective quotient directions of V/R. Each chart is an affine F_3^2 with axes s,t at infinity, and an exclusive host meets exactly four charts, in one affine line parallel to its label in each. Indeed its image in V/R has vector dimension two. Its three exterior shorts occur in distinct charts: two on a line of its label would form a collinear triple together with the label. Thus exactly three of the four affine lines contain a short, and one contains none.

If delta=1 the common host fills one whole chart and has two exterior shorts there. No exclusive host can meet that chart, since its affine line would produce a vector two-space in the intersection with the common host. If delta=0 there is no such chart.

Call a chart mixed if it meets both types of exclusive host. In a mixed chart, the two transverse affine lines meet at a short (otherwise nonshort ownership is violated). There can be only one line of either label: two distinct parallel lines would intersect the opposite line at two distinct shorts, giving three collinear shorts with that opposite label at infinity. Coincident parallel lines from different hosts are impossible by the host intersection bound. Consequently each mixed chart contains a unique short on both exclusive lines; every exterior short belonging to two different labelled hosts arises in exactly one such chart. Let q be the number of mixed charts. Since each of these q shorts has positive weight, q<=108-W. Each exclusive host has at most three mixed charts, so q<=3 min(h_s,h_t).

Let R0 be the number of exterior shorts belonging to no labelled host. Count the union of exterior short incidences in labelled hosts, using the 3(h_s+h_t) exclusive incidences, subtracting q duplicates, and adding the 2 delta exterior shorts in the common host. This gives

    110 - R0 = 3(h_s+h_t) - q + 2 delta,
    q = 9 W - 104 - 4 delta + R0.

Hence at W=21: 85-4 delta <= q <= 87. This strengthens the earlier fully-separated-point lower bound (83-8 delta) for mixed charts, because the present count includes points of weight >1.

## Exact internal weight cases

At W=21, the weights a,b<=12 leave only (9,12) or (10,11). When delta=0, (9,12) is impossible: h_s=28 implies q<=84, but q>=85. When delta=1 and (a,b)=(9,12), h_s=27 and q=81 exactly. Every one of the 27 smaller-label exclusive hosts then has three mixed charts. More generally at least max(0,q-2h_s) smaller-label and max(0,q-2h_t) larger-label hosts have three mixed charts (count their degrees in the mixed-chart incidence graph). If a label host has no mixed chart, it consumes three units of its side's total deficit 3h_i-q. Thus two or more same-label hosts with identical projected quotient line can occur only among the at most floor((3h_i-q)/3) zero-mixed hosts: otherwise that chart would have two same-label lines.

## Coverage and empty chart constraints

Write n_s,n_t for the pure charts (exclusive label s only, t only), n=n_s+n_t, U for charts with neither label nor common host. Then

    n + q + U + delta = 121.
    ell_s = 4 h_s - q, ell_t = 4 h_t - q.

Every pure chart contains at most three parallel lines of its label; no two are coincident. Therefore ell_i <= 3 n_i. At W=21 the total pure line count is 260-8 delta-2q. Its deficit from total pure chart capacity is exactly

    3 n - (ell_s+ell_t) = 103 + 5 delta - q - 3 U >= 0.

So U<=6+3 delta. In other words at least 115 charts meet a labelled host in the no-common-host case, or at least 112 with a common host (including its full chart).

Let F be the number of pure charts with all three parallel lines. Since the others contain at most two lines, ell_s+ell_t <= 2n+F, giving

    F >= 18 - 6 delta + 2 U.

Moreover the number J of pure charts containing no exterior short satisfies J >= n - (110-2 delta-q), because the q mixed charts and common chart account for at least q+2 delta distinct shorts outside pure charts. With 3n >= 260-8 delta-2q this yields 3J >= q-70-2 delta >= 15-6 delta. Thus J>=5-2 delta.

These counts concern all possible geometric configurations satisfying the original W102 assumptions; they are not claims that any feasible arithmetic row is realizable. The exact enumerator charts.mjs enumerates q,n_s,n_t in the weight-21 cases, with no additional geometry assumed. It checks the resulting 400 feasible rows, including the impossibility of the (9,12), delta=0 case. The table in charts-regression.json gives the minima and maxima of necessary bounds, not independently constructed extremizers.

ChartIncidence.lean formalizes only the linear arithmetic deductions, not the affine geometric argument. Previous five auxiliary declarations have actual native receipt native-48890967096.json. Independent owner review of the written geometry and new source is still required.
