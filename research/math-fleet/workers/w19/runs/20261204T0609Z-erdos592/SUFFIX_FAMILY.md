# The countable trailing-four negative family

For countable δ, the actual registered predicate R(β) is false at
β=ω^(δ+4). In particular R(ω^n) is false for every natural n≥4. The
graph on which this holds has order type ω^(ω^(δ+4)). This covers
more than finite cores: δ itself may be an infinite countable ordinal.

The lower alphabet has order type ω^(ω^δ). A countable alphabet has an
injective code into ℕ, and any infinite subset of codes has elements
above every finite bound. Four layers of shortlex words above that
alphabet have the required order type. Quantitative freedom in each
layer supplies two actual members of every full subset, together with
their fixed outer lengths and marked leaf shapes. Coordinatewise
encoding into the concrete W4 graph preserves these traces and gives
an edge. No step assumes that the encoded image of a full subset has
full W4 order type.

The Lean endpoints [negative_lift, negative, and finite_negative](lean/W19SuffixNegative.lean)
are unconditional graph results. [CountableDownlift](finite-model/W19CountableDownlift.lean)
transports the small coding ordinal to any countable δ in the target
universe. The [endpoint audit](verification/W19SuffixNegative/audit-summary.json)
shows the exact compiler, source digest and axioms, and the [source
receipt](verification/W19SuffixNegative/receipt.json) has the command and
empty stdout. [FOUR_CORE.md](FOUR_CORE.md) explains the base case.

This family is a proper part of the historically negative four-or-more
summand region. It does not prove the open three-summand case, in particular
β=ω³. The worker remains IN_PROGRESS on the full classification.

## Range consequences

[W19SuffixRegion.iff_before_omega_omega_except_three](lean/W19SuffixRegion.lean)
proves the canonical equivalence for every countable β<ω^ω **except
β=ω³**: the only positive values on that domain are 0, 1, 2, ω and ω².
The statement is silent at the excluded point and at the upper endpoint.
For every countable δ the same module proves that the open interval
ω^(δ+3)<β<ω^(δ+ω) is entirely negative: an additive principal β there
has a trailing-four exponent, and every other β is already negative by
pinning. All these statements have separate native builds and axiom
receipts; see the [range audit](verification/W19SuffixRegion/audit-summary.json).

## Three successor steps following a positive prefix

[W19ThreeOuterNegative.negative](lean/W19ThreeOuterNegative.lean)
proves the negative relation at β=ω^(δ+3) for **positive** countable δ in
every universe. For example δ=ω gives β=ω^(ω+3), not previously obtained
from γ=δ′+4. A recursively defined well-founded tree represents the
bottom countable ordinal in the order of its finite leaf paths. Even when
those paths have unbounded lengths, any sufficiently large set of actual
leaves supplies a sequence of positions whose labels can exceed any
prescribed finite bounds. Three outer word layers then supply the fixed
graph witness. See the [representation](lean/W19PrefixRepresentation.lean),
[extraction](lean/W19PrefixPrograms.lean), and
[final axiom receipt](verification/W19ThreeOuterNegative/audit-summary.json).

As a consequence, the negative interval for positive countable δ includes
its lower endpoint: ω^(δ+3) ≤ β < ω^(δ+ω) for countable β.
[W19ThreeOuterRegion](lean/W19ThreeOuterRegion.lean) also checks the example
δ=ω directly. No conclusion at β=ω³ or the upper endpoint follows.
