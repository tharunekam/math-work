# Minimum decision widths of the finite minimax examples

The finite width inequality k≤w_L+bΣ_(j<L)wⱼ, its proof by charging the first prefix collision, and the regular geometric-ray classification already appear in [DigitReaderObstruction.md](DigitReaderObstruction.md). The [core Lean injection](finite-packing/DigitProgramWidth.lean) records the deterministic prefix/suffix exchange argument for checker replay.

## Exact width for the two current extremal examples

The [replay program](digit_program_width.js) computes the smallest possible maximum layer width over all bit orders, for complete deterministic layers including the rejecting residual. At a subset M of bits already read, two prefixes can merge exactly when their sets of acceptable assignments to the remaining bits agree. Enumerate these residual sets, including the empty one when appropriate, to find w(M). Then

    P(M)=max(w(M), min_{i∈M}P(M−{i})),
    T(M)=w(M)+min_{i∈M}T(M−{i}).

P minimizes peak width, T total layer width. The two criteria may choose different orders. Twelve bits suffice for the optimal rank-15 row and the current rank-16 incumbent. Both require peak width exactly nine. The minimum total layer widths are 67 and 70, respectively. The [receipt](receipts/digit-program-width.json) gives the explicit bit orders, all their layer widths and source hash. An independent explicit truth-table calculation tried the 24 bit orders for each of the 1,919 Sidon subsets of [0,16), matching both dynamic programs throughout.
