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
