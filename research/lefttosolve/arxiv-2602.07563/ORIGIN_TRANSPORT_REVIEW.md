# Review of the marked-prefix and logarithmic-transport proofs

The combined result is a fixed normalized disk of radius 1/512 for **every exactly saturated board**, together with an explicit inverse-log-squared disk for every remaining board. The first statement includes all square ranks. These are ordinary mathematical proofs of the physical transform. They do not prove the conjectured radius one and have no Lean or official submission verdict.

## Dependencies and independent checks

The [square manuscript](FIXED_SATURATED_ORIGIN_DISKS.md) proves the physical survivor equation and the analytic norm propagation, using an earlier saturated polymer seed. The [uniform marked prefix theorem](UNIFORM_MARKED_PREFIX_CLUSTER.md) supplies the stronger seed for arbitrary matching prices. The [finite-horizon manuscript](FINITE_HORIZON_LOG_TRANSPORT.md) uses those two inputs and retains the dissipative term to reach the actual finite terminal evaluation.

The root read all three proofs, the earlier saturated polymer identity, and the primary cluster theorem. A second reviewer independently checked the square proof; the transport author independently checked the general prefix construction. The [review receipt](ORIGIN_TRANSPORT_REVIEW.json) pins all sources. The root's separate [survivor checker](check_survivor_log_transport.mjs) matches forward endpoint masses against backward conditional transforms at 468 exact arguments. It also checks 7,164 coefficient identities, 1,807 stationary evaluations, both finite and infinite endpoints, and fifteen rational constant inequalities. Eleven zero stationary-price denominators are handled without making the invalid stationary division.

## The prefix construction

In the division-free lifetime expansion, a surviving particle pays the terminal mark, while a death chooses exactly one endpoint and its remaining fraction of that stage. The horizon integral supplies d! and a power 1+d at a stage with d deaths. Splitting a permutation of the death labels into disjoint directed cycles reproduces the factorial exactly. Each cycle's auxiliary exponential variables supply the extra denominator powers; independent gamma jumps supply the single remaining power.

For a nonconflicting tuple, coverage at stage l is at most l. This bounds all attractive cross interactions by the stated cycle and jump stability functions. The single-cycle self factor belongs to the activity measure and is counted separately. It consumes a second copy of the attraction allowance in the weighted integration, as the manuscript's estimate requires.

The per-label cycle envelope and the geometric count are valid for every prefix length. Counting each directed cycle containing a distinguished label by its remaining ordered labels gives the stated j^(s-1) bound. Counting covered labels bounds total coverage at a stage even though endpoint choices are not independent. The hard-core, cycle-to-cycle, and cycle-to-jump bounds fit their assigned criterion with strict slack.

The needed cluster result is [Poghosyan–Ueltschi, Theorem 2.1](https://arxiv.org/pdf/0811.4281), using Assumption 2' and its improved fixed-root factor stated after (2.9). Both jump cutoffs are retained until the theorem is applied. After singleton free jumps are subtracted, rooting at a cycle gives the uniform absolute logarithm bound. The remaining finite endpoint integrals justify removing the cutoffs. This establishes a finite logarithm and a positive lower bound; nonvanishing is not inferred merely from pointwise limits of nonzero functions. The root independently reproduced all 432 exact endpoint comparisons, including 36 with a vanishing individual price denominator.

## Logarithmic propagation and continuation

The constant zero-survivor flux in the physical row is necessary. Including it gives the displayed differential equation for the full endpoint polynomial. At the stationary center the derivative term vanishes, so the next centered constant is known nonzero from the preceding polynomial. At an infinite final horizon, the newly born particle gives the additional factor 1+p; this is distinct from finite final evaluation at mark zero.

The coefficient inequality retains the real part of each log pivot. The nonlinear derivative is bounded by X/(1+X), and the Wiener norm is an algebra. Translation subtracts a constant and hence contributes only its derivative norm. Its factor r/R is correct: the degree-l contribution is at most l r (r+|Delta|)^(l-1).

The continuation argument does not assume the conclusion. Begin inside the centered logarithm's actual convergence radius and below a fixed temporary norm barrier. On that region the coefficient operations are valid and yield a strictly smaller bound. A first barrier crossing is excluded. A first polynomial zero, including one on the target boundary, would give a genuine pole in the radial logarithmic derivative; its coefficient norm would diverge. The uniform improved bound excludes that alternative as well. This proves the entire closed mark disk.

For the square proof the seed degree is J=floor(k/48). The cases J=0 require no polymer estimate, and the late-stage bounds still hold because k/(J+1)<48. Rank one is treated by its exponential law. All seed-distance, source, translation and absorption constants have positive slack. The same late-stage proof uses only the two price bounds supplied by the general prefix theorem, so it extends to every exactly saturated rectangle.

## Retaining dissipation at a finite terminal horizon

For m>k, set g=m-k and H=1+log(m/g). The radius choice is positive whenever u is nonzero. The first old logarithm is bounded from the seed's root distance; subsequent ones use translation. The temporary barrier bounds X by 0.0077/H. The manuscript's exact constants leave a real dissipative margin at least (1-1/(100H))/(m-j).

Keeping that margin, and using the second derivative norm at least the first derivative norm, produces the stated scalar majorant recurrence. Its cumulative harmonic loss is at most H, and its product amplification is at most exp(1/100). Thus its bound 3H improves the temporary 8H barrier. The final mark zero is strictly inside the last centered disk. At u=0 the transform is one and no zero-radius argument is needed.

Choosing the larger board dimension for m maximizes this guaranteed radius. Since g is a positive integer, m/g is at most k+1, yielding a uniform radius for all finite boards. Combined with the saturated result this gives the all-board entry in [ORIGIN_DISKS.md](ORIGIN_DISKS.md).

## Remaining obligation

Every theorem reviewed here concerns the full physical transform on its stated disk. None excludes zeros on the whole normalized unit disk for arbitrary boards. The target stays in progress, its lease remains active, and no official_checked or publisher-ready record is created from this mathematical review.
