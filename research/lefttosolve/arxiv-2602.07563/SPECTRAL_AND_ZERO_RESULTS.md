# What is proved about the matching numerator zeros

Let \(P(0)=1\) be the original cleared recurrence numerator in \(u=kz/(mn)\),
and let \(\lambda\) run over the eigenvalues of its reduced matrix, so zeros
of \(P\) are \(1/\lambda\). The all-rank conjecture asks whether even one
zero can occur in \(|u|<1\). The results below leave that question open.

| Question | Result | Proof |
|---|---|---|
| How many zeros can lie in the entire closed unit disk? | \(O(k\log(2k))\), uniformly in integer \(m,n\ge k\), out of \(k(k-1)/2\) zeros. | [Tilted annuli](dyadic-closed-disk-zero-count.md) and [independent polynomial argument](independent-review/CLOSED_DISK_LOCAL_JENSEN.md) |
| Can the genuine path constraints improve that result? | \(O(k[1+\log(m/(m-k)+n/(n-k))])\) for \(m,n>k\); in particular \(O(k)\) for fixed positive unmatched fractions on both sides. | [Sharp path occupancy](path-count-near-unit.md), [1,304 graph checks](PATH_SCALE_OCCUPANCY_CHECK.json), [replay](check_path_scale_occupancy.py) |
| What if only the exact matching pivots and positive path probabilities are used? | A different mixture with those exact pivots, and freely chosen paths and probabilities, can have \(\Omega(k\log k)\) simple interior zeros. This is not a counterexample to the matching conjecture. | [Exact pivot construction](independent-review/EXACT_PIVOT_HOLDING_OBSTRUCTION.md) |
| Can a zero be arbitrarily distant at a fixed rank? | All have \(|u|<4k^2\). The whole unbounded half-plane \(\Re u\le1\) contains only \(O(k\log(2k))\) zeros. | [Matching-specific exterior proof](exterior-zero-free.md), [sharpened constant](independent-review/EXTERIOR_ZERO_REVIEW.md) |
| What does the bulk of the spectrum look like? | The reciprocal zeros tend to an explicit real distribution on \([0,1]\). Ordinary \(W_1\) distance to the finite-aspect comparison law is \(O(\log^2(2k)/k)\); there is convergence through \(W_4\). | [Limiting distribution](limiting-spectral-law.md), [quantitative proof](quantitative-spectral-law.md), [unbounded costs](unbounded-spectral-transport.md) |
| Which saturated boards have a unique first real zero in the specified endpoint interval? | Every integer board \(m>k\ge3,n=k\), every real algebraic height \(m\ge k+1\), and at ranks 3–20 every real height \(m\ge k\). The square has a separate all-rank result. | [All-rank nonsquare theorem](rectangular-extremum/CONTINUOUS_SURPLUS_UNIQUENESS.md), [fractional bridge](rectangular-extremum/FRACTIONAL_BRIDGE.md), [square result](ALL_RANK_LOCAL_ZERO.md) |

**What Lean checked in this packet.** The [slit holding-factor file](lean/SlitHoldingBound.lean)
proves nonvanishing and the modulus bound for one factor and the common bound
for finite products and positive mixtures; see its [raw receipt](spectral-kernel/slit-holding-lean-receipt.json).
The [triangle and binomial kernel report](rectangular-extremum/TRIANGLE_AND_BINOMIAL_KERNEL.md)
records the recurrence-table uniqueness and the positive finite-prefix theorem,
with source and axiom audits. The zero-count, transport, obstruction and full
interval-classification proofs are mathematical results with the stated
checks; they do not have a full Lean verdict. No catalog completion or prize
is asserted by this research packet.
