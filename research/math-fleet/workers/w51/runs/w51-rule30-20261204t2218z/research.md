# Eastern strip witnesses under a periodic Rule 30 center

Assume the actual single-seed center repeats a word of length `p > 0` from time `N`. Write `x_j(t)` for the Boolean cell at physical site `j`. The following are conditional deductions in ordinary mathematics. Each can also be applied as a finite implication to the eastern half driven from the true row at `N` by the proposed clock. The remaining root obligation is to show that every proposed clock violates one of these conditions.

## A reset identity on sites 1 and 2

Set `c=x_0`, `a=x_1`, `b=x_2`, and let `P(t)` be the XOR of the center bits at `N,...,t−1`, with `P(N)=0`. Write `A(t)=a(t) xor P(t)`. The Rule 30 update gives the exact identity

    A(t+1) xor A(t) = (not a(t)) and b(t).

Indeed, `a(t+1)=c(t) xor (a(t) or b(t))`, and `P(t+1)=P(t) xor c(t)`. Thus the change in `A` is exactly the event `(a,b)=(0,1)`. At each such event `A(t)=P(t)` just before the flip. The values of `P` at successive events therefore alternate. Equivalently, whenever `b(t)=1`, the new corrected bit is set to `1 xor P(t)`; between those ticks it stays unchanged. These identities require no periodicity.

Let `u=N+pi+s`, `v=N+pj+s` for aligned epochs `i<j`, and let `H` be the XOR of one center period. Over `[u,v)` the number of effective events has parity

    a(u) xor a(v) xor ((j−i mod 2) and H).

The W21 theorem supplies, for every fixed `K`, all sufficiently large `n`, and every `i<j≤n+K`, some `0≤s<pn` at which the center is white and `a(u)≠a(v)`. Taking `i=n`, `j=n+2`, `K=2`, the number of effective events is odd on a specific interval of length `2p` beginning at that white-center tick. In particular each window

    [N+pn, N+p(2n+2))

contains an effective event for every sufficiently large `n`. Let `n₀` qualify and define `nₖ₊₁=2nₖ+2`. The disjoint half-open windows of consecutive endpoints each contain an event. By time `N+p((n₀+2)2ᵏ−2)` there have been at least `k` events since `N+pn₀`. As their prefix colors alternate, each color has occurred at least `floor(k/2)` times. No density estimate follows from this count.

## Branching at every finite eastern depth

Fix `K`. Use a single W21 threshold `n₀(p,N,K)`. For every `n≥n₀`, every eastern depth `d≥1`, and every starting epoch `s≥0` with `s+2^d≤n+K`, there are two times separated by `q p`, with `1≤q≤2^d`, such that all of the following hold:

- At these two times the bits at sites `1,...,d` agree exactly, and the common bit at site `d` is white.
- The bits at `d+1` differ. One more update first distinguishes the strips exactly at site `d`.
- Both times lie in `[N+ps, N+p(s+2^d+n))`. Their common phase is a phase of the proposed clock. The later observable mismatch at site 1 occurs at a white-center tick; the earlier split at site `d` may occur at any clock phase.

**Proof.** Consider the `2^d+1` eastern strips at epoch starts `s,...,s+2^d`. The strips have only `2^d` possible states, so epochs `i<j` have the same state. Their lag is `q=j−i`. The W21 hypotheses give a site-1 mismatch at an offset `0≤h<pn`, with white center. Since the initial strips agree, `h≥1`. Let `r+1≤h` be the first positive offset at which the strips differ. At offset `r` the strips and center agree. Thus for sites `1,...,d−1` the whole input triple agrees, as does their output at `r+1`. At site `d` the left and center inputs agree and the two outputs differ. The truth table for `left xor (center or right)` forces the common center input to be white and the right inputs to differ. Taking times `N+pi+r` and `N+pj+r` gives the bounds. This proof works simultaneously at every allowed depth. Taking `s=floor(n/2)` and `K=0` permits depths growing logarithmically with `n`.

Consequently, within that interval no deterministic function of clock phase and the current `d` eastern bits can predict every next `d`-bit state. The two inputs to that function coincide and the next states differ. For each fixed depth, taking unbounded starting epochs proves that at least one *fixed* lag `q p`, clock phase and strip state has this two-continuation behavior infinitely often, by the finite pigeonhole principle.

## Effective finite deadline using the actual left edge

The same branching conclusion has an explicit deadline for every `s,d`, without the auxiliary window theorem or its unknown threshold. Among the same `2^d+1` starts choose `i<j` with an equal eastern strip. Put `T=N+pi`, `U=N+pj`. The center traces agree at all common offsets by periodicity. If the traces at site 1 also agreed through offsets `0,...,U−1`, the two initial rows would agree at site `−U`. Left inversion gives this implication by induction: each earlier left cell is the XOR of the next center cell and the OR of the current center and right cell. Decoding a western cell of depth `U` at offset zero requires center samples at offsets `0,...,U` and site-1 samples at offsets `0,...,U−1`. But the singleton has value zero at `−U` at age `T<U` and one there at age `U`. Thus there is a site-1 mismatch at some offset `h<U`. Applying the first-divergence argument gives a branching input at `r` with **`r+1<U`**. Both clocks, strips and exterior bits can therefore be tested before absolute time `2U`. This finite argument doesn't require the site-1 mismatch to have occurred with white center.

These input endpoints are sharp for the west decoder on arbitrary supplied traces. At depth `d≥1` its dependence on its two latest samples has the form `c(d) xor (c(d−1) or e(d−1)) xor B`, where `B` depends on center bits strictly before `d` and eastern bits strictly before `d−1`. It is immediate at depth one. At each further depth, only the time-advanced depth-`d−1` term reaches those two latest inputs. Flipping `c(d)` always changes the output, and flipping `e(d−1)` changes it when `c(d−1)=0`. This is a statement about the decoder on arbitrary traces, without a worst-case attainment claim for pairs of singleton ages.

The canonical Lean source `strip/Rule30FiniteDeadline.lean` implements this argument with `W51.WestInverse.window_test` and `W51.Rule30Strip.cut_of_discrepancy`. Its endpoint theorem is `W51.Rule30Strip.finite_deadline`. The predecessor module `strip/Rule30StripBranch.lean` also states the W21-window transfer with the aligned-window hypothesis explicit. In [hosted run 47438688778, job 145410429732](https://github.com/tharunekam/math-work/actions/runs/47438688778/job/145410429732) the compiler returned exit code 0 for both modules and for the west decoder. Both `finite_distinguishes` and `finite_deadline` depend only on `propext`, `Classical.choice` and `Quot.sound`. Their checked source SHA-256 was `202f6a4fae7368256266d5f292b394ff2c672e6cd8f056ae263a1515418122b6`. The separate Age17 module caused the aggregate job to fail.

The same finite comparison removes the asymptotic threshold for the binary gate count. Fix any age `T≥N` and put `U=T+2p`. The center traces at these ages agree through offset `U`, giving an eastern discrepancy at an offset `h<U`. Since a clock block of length `2p` has even XOR, the gate count on `[T+h,U+h)` is odd. This gives an effective gate in `[T, 2U−1)` for every `T≥N`. The last admissible gate tick is `2U−2`. The argument only reads center values through absolute time `2U`. The interval sequence `T₀=N`, `Tₖ₊₁=2Tₖ+4p−1` thus yields at least `k` effective gates before time `(N+4p−1)2ᵏ−(4p−1)`, with alternating prefix colors and explicit constants valid from the onset.

**Finite rejection criterion.** Given a clock candidate and the actual eastern half at its onset, evolve the right half independently. If for some fixed `K` and arbitrarily large `n` some admissible `s,d` and a deterministic phase-and-strip predictor pass every transition on the indicated finite interval, the center cannot have that period from the proposed onset. Establishing this predictor property for all `N,p` remains open. An exact long finite run alone does not suffice, because the W21 threshold is existential.

## Evidence and provenance

W21 proved the all-period aligned-window premise in `SponsorVisibleEpoch.lean` against the sponsor kit. The proof uses the sponsor's horizontal vocabulary and masked two-column reconstruction. Earlier work establishes Jen's exclusion of two periodic columns, eight-cell finite relaxations excluding classes of clock words, and width-dependent clock languages for the alternating wall. The gate identity is an elementary reformulation of Rule 30. The conclusions here combine that identity, finite pigeonhole and first divergence with the W21 window theorem, yielding explicit short-lag and time bounds for every width. A targeted prior-art search did not establish historical priority for these corollaries.

- [W21 theorem at immutable commit](https://github.com/tharunekam/math-work/blob/c2aa1ae5b1add44683b22d4778ce7c4b352fda50/research/math-fleet/workers/w21/runs/w21-20261204t0653z-rule30/forward/SponsorVisibleEpoch.lean)
- [Sponsor equivalents and previous results](https://github.com/WolframInstitute/Rule30PrizeKit/blob/9cf48d591785a51168f591c763de379ae7bb22b6/equivalents/CATALOG.md)
- [Wolfram's reviewed submission index, including finite eastern strips](https://www.wolframcloud.com/obj/rule-30-prize/Agents/submissions)
- [Period-two finite-strip channel language](https://github.com/lhallee/rule30-open/blob/main/Rule30Open/PeriodTwo/ChannelLanguage.md)

`python3 test_eastern_forcing.py` exhausts 8,192 six-tick histories for the reset identity, including 12,288 events. It then runs every binary clock of period length 1 through 4 from all 32 eastern seeds supported on the first five sites. Across depths 1 through 4, 80,373 epoch pairs initially had matching strips. Of these, 17,857 exhibited a later site-1 mismatch at a white-center tick within the test horizon. All 17,857 satisfied the claimed first-split conclusion, with witnesses at all four depths. The exact counts and sample coordinates are in `eastern_forcing_tests.json`. The tests validate the finite transfer and its indexing. They do not test the infinite single-seed premise or supply a Lean checker receipt.

The same script checks the two latest decoder inputs on all 680 binary trace pairs at depths 1 through 4. It also reconstructs the two different cells at position `−U` for all 1,176 singleton age pairs `0≤T<U≤48`, using exactly `U+1` center and `U` eastern samples.

For the W21 example with onset 7 and proposed word 01, the independently driven eastern trace has identical 77-bit windows beginning at absolute ages 63 and 77. Under the proposed clock, those ages also have matching center traces through offset 77. The finite left-edge comparison therefore certifies failure by age 154 directly from the row at age 7 and the proposed word. W21's factor-count example for the same candidate reported a bound of 350. Direct singleton simulation first disagrees with that particular candidate at age 9. The certificate demonstrates the finite criterion on one candidate.
