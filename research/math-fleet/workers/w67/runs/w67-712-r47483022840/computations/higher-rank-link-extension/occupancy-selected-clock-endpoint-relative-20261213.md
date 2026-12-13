# Endpoint relative correction: all-rank selected-clock lower strand

Fix a target child and a same-type matched pair from the existing dyadic matching. Write v=1-p*t (selected child clock t), R=A v^e for either marginal request probability, C=D v^f for the common-blocker absence probability. The exact fixed-priority products give 0<=A<=D<=1 and 0<=f<=e: the common competitors are a subset of the competitors of either parent, excluding the selected child. For 0<C and R<1 the exact relative excess over independent parent survival is

  delta(v) = R^2(1-C)/(C(1-R)^2).

On the nondegenerate interior (v>0, A>0, 0<C<1, R<1), logarithmic differentiation gives
  v delta'(v)/delta(v) = 2e/(1-R) - f/(1-C).
Its sign is that of H(v)=2e(1-C)-f(1-R). Since
  v H'(v) = e f (R-2C) <= 0
(the inequality follows from R<=C), H is nonincreasing. Hence delta is nondecreasing followed by nonincreasing, possibly with one portion empty or a plateau. In particular its minimum on any closed interval inside the nondegenerate domain is at an endpoint. If e=0, f=0 the ratio is constant where defined; if A=0 or C=1 the useful excess is zero. At C=0 or R=1 use the conservative relative increment zero (and the old division-free or mixed-endpoint bound). Continuity handles the other endpoints. This covers arbitrary ranks and multiplicities, with no independence assumed between distinct pairs beyond the existing conditional Harris association.

At each clock interval compute directed lower R and upper C at BOTH endpoints. The exact-relative increment is increasing in R and decreasing in C, so the minimum of the two directed endpoint values is valid throughout. Take max with the preceding mixed-endpoint directed bound; preserve all previous second-order and dyadic matching terms. This uses the same fixed construction, priorities, repair and masses. The replay patch performs all operations at the existing integer scale 10^30. No division by zero; it uses a zero endpoint correction in exceptional cases. This is a stronger interval estimator, not a global optimum or exact root.

Finite exact rational regression on denominator 8, 0<=f<=e<=6 and all ordered A<=D on the grid: {"checks":105840,"intervals":45360,"strict":19992}. This checks interior values against both endpoints' minimum and counts strict improvements over mixed endpoints; it is corroboration of the analytic proof, not a Lean proof. Density replay pending.

## Exact directed replay

d(20,14) >= 999165554031112862797623236671/10^30 (gain 1193330990847/10^30); d(19,14) >= 997680192473585150153918150116/10^30 (gain 3663105860097/10^30). One confirmed exact directed replay, same dyadic pairs and original repair numerator. Exact saving differences and floor assertions independently rechecked. Root IN_PROGRESS.
