# Anchor-capacity helper scope

Status at handoff: complete proof draft, not yet kernel-checked. No `sorry`,
`admit`, or custom axiom is present. The hosted pinned-toolchain compilation
and the separate `AnchorCapacityAxiomGuard.lean` must pass before this helper
is described as verified.

`C4AnchorCapacity.lean` states the exact finite set-system implication:

- `B` is any finite index set and `T` is any finite point set.
- Every support `S b` for `b ∈ B` lies inside `T` and has size at least `r`.
- Distinct indexed supports meet in at most one point.
- `2 ≤ r` and `T.card < r ^ 2`.
- Conclusion: `B.card ≤ T.card`.

There are no assumptions of regularity, equal support sizes, nonempty sets,
an independence condition, or a graph representation. The empty ambient set
and `r = 2` are included. For each point, the erased incident supports are
disjoint, giving `fiber.card * (r - 1) + 1 ≤ T.card`. The strict square
threshold then gives `fiber.card ≤ r`; incidence double counting finishes.

The threshold is sharp as a universal statement: the affine plane of prime
order `q` has `q^2` points and `q(q+1)` lines of size `q`, with line
intersections at most one. This counterexample family is documented and
computationally checked in `research/global-exchanges.md` and its script;
it is not formalized by this Lean helper.

This proves an obstruction to a short anchor-exchange strategy, not the root
Erdős 159 conjecture. In particular it establishes no independence exponent
strictly above one half. It is a research helper, not an upstream root-proof
submission.

## First compiler diagnostics and correction

The hosted check recorded in `audit/w41-helper-run5-job.log` rejected the
unparenthesized constant summand `∑ _b ∈ fiber, r - 1`: Lean parsed this as
`(∑ _b ∈ fiber, r) - 1`. The resulting reported goal was the false identity
`fiber.card * (r - 1) = fiber.card * r - 1`, followed by a `sum_le_sum`
unification failure. The summand is now explicitly parenthesized as `(r - 1)`.

The same compile warned that `[DecidableEq β]` was an unused automatically
included section variable in two lemmas. That unnecessary section variable
was removed from the entire module and from the exact guard. Only the point
type's `[DecidableEq α]`, which is required to express the support
intersections and filters, remains in the public interface. No linter was
disabled. These corrections await a fresh compiler run; the initial failure
is not treated as a verification success.
