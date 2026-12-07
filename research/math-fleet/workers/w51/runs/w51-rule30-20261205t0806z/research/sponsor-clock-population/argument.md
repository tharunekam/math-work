# Initial black-site spacing under a finite Rule 30 clock

Let $L(j)$ be the initial color at western depth $j$ in the sponsor’s zero-boundary dynamics. Assume $L(1)$ is black. For any $d,T\geq 0$ and $P>0$, suppose the wall readings at $t$ and $t+P$ agree whenever $T\leq t$ and $t+P<d+2(T+P)$. Then some western depth in $(d,d+2(T+P)]$ is initially black.

## Finite wall clock

Suppose the indicated block is white. If $d=0$, it contains depth one. Otherwise truncate $L$ at depth $d$. Its last black cell has depth $m$ with $1\leq m\leq d$. The sponsor’s `zero_run_local` gives equality of the original and truncated wall columns at all times strictly below $d+2(T+P)$.

Set $\ell=T+d+2P-1$. The assumed period transfers to the truncated wall throughout the window ending at $T+\ell$. The sponsor’s `jen_clock`, the finite-window form of Jen’s argument credited to David Condrey, gives $\ell+2\leq T+m+2P$. But $\ell+2=T+d+2P+1>T+m+2P$.

## Alternating center

For a black-start alternating center the reconstructed western wall is black at even times. At odd time $2s+1$ it is the complement of the driven eastern gate $u(s)$. A period-$p$ gate after $T$ gate samples therefore gives a period-$2p$ western wall after $2T$ physical ticks. Every eligible block of $4(T+p)$ initial western cells contains a black site.

For an alternating realization through horizon $h$, group the first $h$ western sites into disjoint blocks of that width. The comparisons $u(s+p)=u(s)$ are needed only for $s\geq T$ with $2(s+p)+1<h$. Each complete block contains a black site. The western population is at least $\lfloor h/(4(T+p))\rfloor$.

In particular, if the western population is at most $M$ and $h\geq 4(T+p)(M+1)$, the physical east neighbor at $+1$ must have different colors at some odd times $2s+1$ and $2(s+p)+1<h$ with $s\geq T$. The bound permits arbitrary initial locations of the occupied sites.

## Evidence

The independent checker reconstructed western rows from temporal columns and separately evolved their whole physical configurations. It checked 2,064 physical time samples and 266,240 proposed clock windows. Of the 89,834 windows satisfying the tested clock, 28,158 give a positive population lower bound. All complete-block tests passed. None of these samples satisfies the deadline’s sparse-population premise.

Stock Lean 4.35.0 verified the general finite wall-clock theorem and the all-depth right-gate block theorem with zero diagnostics and standard axiom audits. The finite physical population and actual right-neighbor deadline passed the stock compiler in the same eight-declaration module. The complete original output, exact source and axiom reports are in the finite-physical-clock receipt.

The sponsor prerequisites are `Rule30ZeroBoundary.zero_run_local`, `Rule30ZeroBoundary.jen_clock`, `Rule30PeriodTwoSideways.Psi_inX` and `Rule30PeriodTwoSideways.Psi_free` at `WolframInstitute/Rule30PrizeKit@86e18fa1a764f0b208cb6de174422dfcc345dfdd`. The unrestricted coupled period-two conjecture and the listed singleton problem remain open.
