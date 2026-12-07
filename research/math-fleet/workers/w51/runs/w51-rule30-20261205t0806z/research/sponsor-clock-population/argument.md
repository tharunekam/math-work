# Black-site spacing under a finite wall clock

Let $L$j$$ be the initial color at western depth $j$, with $L(1)$ black. Suppose its zero-boundary Rule 30 wall column has period $P>0$ from time $T$ through the times tested below. Each block of $2(T+P)$ consecutive western cells contains a black cell. This statement allows arbitrary colors on both sides of the block.

## Finite-window argument

Fix a proposed all-white block at depths $d+1$ through $d+2(T+P)$. The case $d=0$ contradicts the initial black wall cell. Otherwise truncate the initial row at depth $d$. Its last black cell has depth $m$ with $1≤m≤d$. The sponsor's `zero_run_local` gives equality of the original and truncated wall columns at every time strictly below $d+2(T+P)$.

Set ℓ = T+d+2P−1. Assume the wall readings at times $t$ and $t+P$ agree whenever $T≤t$ and $t+P<d+2(T+P)$. This transfers the period test throughout the truncated window ending at $T+ℓ$. The sponsor's `jen_clock`, the finite-window form of Jen's argument credited to David Condrey, yields ℓ+2 ≤ T+m+2P. The left side is T+d+2P+1, which exceeds T+m+2P.

## Alternating center

For a black-start alternating center, the reconstructed western wall is black at even times, and at odd time $2s+1$ it is the complement of the driven eastern gate $u(s)$. A period-$p$ gate after $T$ gate samples therefore gives a period-$2p$ wall after $2T$ physical ticks. Apply the previous argument to disjoint blocks of width $4(T+p)$ terminating inside the observed radius $h$. If $u(s+p)=u(s)$ whenever $s≥T$ and $2(s+p)+1<h$, the western initial population through depth $h$ is at least floor(h / $4(T+p)$). The sponsor's sideways uniqueness fixes exactly these depths for every alternating realization through $h$.

Consequently, an alternating window with at most $M$ western black cells and $h≥4(T+p)(M+1)$ has a physical eastern gate disagreement at some $s≥T$ before the deadline $2(s+p)+1<h$. The positions of the occupied western sites are unrestricted.

## Evidence and scope

The direct checker reconstructs the western row from temporal columns and independently evolves the whole physical row. It verifies 2,064 physical time samples, checks 266,240 proposed finite windows, and confirms every contained-block inequality on the 89,834 windows that satisfy their clocks. Of these, 28,158 give a positive population floor. The sample contains zero instances satisfying the numerical deadline premise. Stock Lean 4.35.0 checked the universal finite-window gap theorem in `W51SponsorFiniteGap.lean` with a clean axiom audit. The physical population and gate deadline consequences have separate pending compiler checks.

Source attribution: `WolframInstitute/Rule30PrizeKit@86e18fa1a764f0b208cb6de174422dfcc345dfdd`, `Rule30ZeroBoundary.zero_run_local`, `Rule30ZeroBoundary.jen_clock`, `Rule30PeriodTwoSideways.Psi_inX` and `Rule30PeriodTwoSideways.Psi_free`. The unrestricted coupled period-two conjecture and the listed singleton problem remain open.
