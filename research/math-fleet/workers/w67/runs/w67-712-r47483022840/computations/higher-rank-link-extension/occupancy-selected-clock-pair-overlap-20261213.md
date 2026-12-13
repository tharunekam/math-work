# Selected-clock paired shared-blocker gain, all ranks

This extends the selected-child pruning estimator, not the separate absent-child repair or foreground upper-bound work. Use the same fixed parent-specific priority arrays and shared independent uniform clocks within each child partition type as in the existing selected-clock construction. Conditional on a particular target child c being selected and on its own clock t, a containing parent requests c precisely if all its competing earlier-type children are absent and all its other same-type children are either absent or have clock later than t. Thus the blocker variables are independent Bernoulli variables on distinct labelled children at fixed t. The blocker presence probabilities are p_h for earlier types h and p_j*t for the target type j. The event that a parent does NOT request c is increasing in these blocker bits. Conditional Harris association therefore applies to any grouping of parents into disjoint blocks.

## Relative pair correction

For two distinct containing parents of the same parent type with the same priority array, their marginal request probability R is identical. Write C for the product of absence probabilities of common blockers and B for the corresponding product on each exclusive blocker set. The exclusive products agree because both parents have the same counts of every eligible type and their common blocker set is the same. Consequently R=C*B and the exact joint nonrequest probability is
    1 - 2*C*B + C*B^2 = (1-R)^2 + C*(1-C)*B^2.
If one common blocker has absence probability z then 0 <= C <= z <= 1. Hence
    C*(1-C)*B^2 >= R^2*(1-z)
by C*(1-z) <= 1-C. Since (1-R)^2 <= 1,
    joint nonrequest >= (1-R)^2 * (1+R^2*(1-z)).
This remains valid when R, C or 1-R is zero. It needs no division or assumption of independence of overlapping parent events. On a clock interval [t0,t1], the marginal R(t)=A*(1-p_j*t)^(N-1) is nonincreasing; use its lower bound at t1. A chosen shared earlier-type blocker gives constant presence p_h; a chosen shared same-type competitor gives presence at least p_j*t0. Use their maximum when both kinds exist. With disjoint pairs indexed by l and individual nonnegative lower increments d_l, conditional Harris and the product inequality product_l(1+d_l) >= 1+sum_l d_l prove
    true survival(t) >= old singleton product(t) * (1+sum_l d_l)
throughout that interval. The multiplicative factor is constant on the interval, so it multiplies any rigorous lower integral estimate for the singleton product, including all prior chord/curvature bounds. The independent-clock lower estimator and pointwise left rectangles remain valid alternatives. This works for arbitrary k>r>2, all probability endpoints, and all finite multiplicities.

## Disjoint pairing and exact counting

For a fixed labelled target child, let m be the number of empty labels. If m<2, use no pairs. Otherwise fix the first two empty labels and apply their transposition to every containing parent occupancy. This is an involution preserving the parent type and its parent-specific priority order, with fixed points left single. In each reverse incidence profile (multiset of occupancies on empty labels) of size L, let c_a be the number of empty labels with parent occupancy a, including zero. Exchangeability under empty-label permutations gives exactly
    L*c_a*c_b / (m*(m-1))
unordered transposition pairs of type a<b: each orbit has precisely one representative with the first label occupied by a and the second by b. The parent intersection is obtained by replacing one b-part by a (or deleting it for a=0); the other a-part, if positive, stays unchanged. Enumerate its rank-r suboccupancies by labelled deletion vectors. A shared earlier-type child with p_h>0 supplies a blocker; at least two target-type children in the intersection supply another competitor distinct from the fixed target. No other shared blocker is assumed. The replay checks profile divisibility, pair-count divisibility, reverse-incidence totals, and 2*pair_count <= L. Pair groups with no identified positive blocker are discarded. Choosing only the first two empty labels avoids any interaction of distinct swaps; a more extensive matching is left for future research.

## Exact certificate

The replay patches the pinned beta-curvature and mixed-third arithmetic evaluators, keeping all earlier directed estimates. A separately downward-rounded earlier-type absence prefix gives a lower bound on R at t1, a downward-rounded shared presence gives 1-z, and all additions and multiplications are nonnegative directed integer operations at scale 10^30. For a group of M pairs the relative increment in scale units is floor(M*Rlo^2*slo/10^60). The previous five-node counts and original selected savings are asserted, the previous complete selected saving is subtracted from the new saving, and all final numerator/floor assertions are retained. Only the selected-clock contribution is replayed; the pinned previous repair numerator is inherited. The construction probabilities, q, priority and repair assignments are unchanged.

Three matching numerical executions (one auxiliary regression initially aborted on a BigInt exponent type mismatch, corrected before publication) yield
- d(19,14) >= 997680192473585119086325956582 / 10^30, gain 16921276 / 10^30, q=246.
- d(20,14) >= 999165554031112847245986735464 / 10^30, gain 966771 / 10^30, q=277.

The independent regression enumerates 9,837 ternary words, 483 profile pair-count checks, 3,279 explicit intersection checks and 28,335 exact rational relative-pair inequalities, 23,275 strict. The replay enumerates 5,426 nontrivial pair groups, 227,892 interval pair-group evaluations, 13,629 positive increments and 1,381 strict estimator wins. These are small but rigorous improvements to the existing construction and the first use of the shared-blocker relative multiplier in the selected-clock strand, not a global optimality or literature-priority claim.

Replay: occupancy-selected-clock-pair-overlap-20261213.js. Receipt: occupancy-selected-clock-pair-overlap-20261213-receipt.json. See receipt for immutable input blob identities. Invoke selectedOverlapReplay with the two source strings, the two final JSON fenced blocks in the pinned Markdown inputs, and the two JSON objects. Run overlapRegression() independently. The Lean request checks the scalar arithmetic bridge only, not the full Harris/probabilistic construction. Root IN_PROGRESS.
