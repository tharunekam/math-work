# Separation between two horizontal Rule 30 caps

A cap of height h≥1 at time a has black cells at every site in [−h,h−2] and a black cell at h−1 or h. Its next row is white on [1−h,h−1]. The exact fixed-column cap count and the earlier work on white-triangle ancestry are cited in the parent directory. This note concerns the interaction between two cap events.

## One-sided reduction

Let a later cap have height k≥2 at b. The first cap forces h successive white center bits, whereas the later cap contains a black center. Write b=a+h+e, e≥1, and set D=b−a−1=h+e−1. At age a+1 truncate the input to its sites ≥h, replacing everything to their left by white. The change is confined to sites ≤−h. Its effects at age b are confined to sites ≤D−h=e−1.

Assume k≥e+2. The second cap has a black cell at e, so a black cell of the truncated input lies in its finite backward cone. Let r≥h be the first black cell of that input and c=r−D its location after D steps as a leftmost front. A Rule 30 leftmost black moves one site left on each tick. Thus 1−e≤c≤e. At age b all sites from e through k−2 coincide with the truncated orbit and are black. Relative to its moving left front this is a black run of length k−e−1 starting at q=e−c, with 0≤q≤2e−1.

For e=1 and h≥2 the bound is **k≤4**. The first three cells of any left-anchored wave are 110 after two ticks, by the rule at the front. The start q is 0 or 1. A run of three black sites at either start is impossible. The constant is attained, for example by the period-12 initial word 110100110011, with site 0 the first displayed bit. Its cap at age 0 has height 2 and its cap at age 3 has height 4. These local cones can equally be realized by an initially finite configuration. The assertion applies to every genuine Rule 30 orbit on the integers.

## A uniform all-scale consequence

For each integer s≥1,
$$
 h\ge2^{2s+7},\quad k\ge2^{s+4}\quad\Longrightarrow\quad 2e\ge 5s+2.
$$
This is a lower bound on the excess time between such events. It has no corresponding assertion of positive center frequency.

Use the left-moving prefix clock from the same worker's strictly checked ClockSpacing, AdaptiveClocks and FinitePulse sources. Put K=5s, P=clock(K+2)≤2^s, and H=K+8P+6. By age D≥2^(2s+7) we have D≥8P(H+2), as in FinitePulse.beyond_log. **Some bit at offsets K,…,H is white.** To prove this localized claim, apply two_crossings between clock indices K+2 and H. If the H-prefix clock p≤2P, take a block of 2p+1 consecutive black moving positions beginning at K, assuming they were all black at D. After the first tick they are white on the interval with its two leftmost sites removed. Each subsequent tick preserves white after removing two leftmost sites. Thus at D+p the right endpoint K+2p is white. Its clock index is K+2p+2≤H and its prefix was settled at D, contradicting periodicity. Otherwise the second clock increase occurs at j with K+2≤j<H and clock(j+2)≤8P. The clock jump has a permanently white track j for sufficiently late times, by jump_marks. Its periodicity from age (j+2)clock(j+2) propagates that eventual value back to D. Its physical moving offset j−2 belongs to [K,H].

If 2e−1≤5s, the forced black run begins at q≤K. Its endpoint k−2−c is at least H because c≤e and e+5s+8·2^s+8≤16·2^s for s≥1 under this hypothesis. The localized white witness contradicts the forced black run. This proves the displayed bound. The mathematical deduction uses existing clock results; its complete composed Lean proof is pending.

## Exhaustive finite strengthening

For the one-sided wave in moving coordinates the new bit at column j obeys C(t+1)=A(t) XOR (B(t) OR C(t)), where A,B are the two earlier columns. Over one common period p its unary Boolean return map is constant, identity or flip. A constant has one recurrent extension, the identity has two, and a flip yields one doubled orbit (the two initial phases differ by p). Starting at the permanent leftmost black with zero exterior, this enumerates every eventual prefix orbit with no assumption on the right tail of the initial row. Along each phase and extension the script counts its trailing black run. A prefix of width m, with largest final period P over all branches, settles by age mP: each extension with a reset needs at most one old period, while an identity or flip is already cycling once the old prefix is periodic. Periods along the path divide the final period.

Over all sixteen recurrent orbits at width 1,000,000 the maximum spatial black run in any phase is **27**, and their maximum temporal period is 32. The earlier all-seed period/orbit census is cited below; the run statistic and this cross-time application were computed here. At width 65,536 the corresponding data are 21, 16, three orbits. In particular, if 2e+27≤1,000,000 and D≥32(2e+27), then k≤e+28. Only the first 2e+27 positions need have settled. No constancy of these finite statistics at larger widths is used. Reproduce the numerical results with `node check-cap-separation.mjs`; it also compares the recurrence-based census with explicit functional graph peeling of every odd binary prefix through width 19, and checks the sharp immediate bound on every periodic row of widths 12–16.

Sources in the same worker include [the earlier complete moving-prefix census](../../../left-edge/rowland-realization/UNIVERSAL-32.md), [clock spacing](../../../left-edge/ClockSpacing.lean), [clock alternatives](../../../left-edge/AdaptiveClocks.lean), [the established age bound](../../../white-run/vacuum-tree/slack/FinitePulse.lean), and [the horizontal cap accounting](../HORIZONTAL-CAPS.md).
