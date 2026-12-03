# Independent mathematical review of the symbolic bin bound

Root review, 3 December 2026. Reviewed core:
`../resume-departure/symbolic_bin_gate.py`, SHA-256
`b55bfff6d0de05bab54942de0c15af3df0c41e37f39bd2986b0be18490583049`.
The independent small-case and full height-six executable replays are in
the audit directory. This is a paper review, not a Lean proof.

## Signed differences

The two frontiers represent the signed digit counts for an integer prefix
and its successor. On appending zero they become `(off, mixed)`, and on
appending one they become `(mixed, on)`. The mixed frontier increments the
positive count in the first frontier or the negative count in the second.
This is exactly the even/odd signed expansion recurrence. The initial
successor consists of the optional single positive top carry. Since the
bin exponent is strictly below the full dimension, that carry is an
available binary coin and its first augmentation has the required chain.

The prescribed count caps increase as lower positions are read. Thus an
unchanged frontier remains admissible. Dominated pairs can be removed:
every later transition preserves coordinatewise domination and all later
guards are upper bounds on those coordinates. Losing both frontiers is
irreversible for the specified prefix restrictions. The final accepted
amount count therefore gives a sound lower bound on protected differences;
all rejected differences are conservatively charged to the pair budget.

Protection itself still requires the stage's exact lower-height room and
mask-mass guards. The automaton alone is not an optimality theorem.

## Residual block counts

After selecting an actual center at least B, every residual below `2A`
is less than `3B`. Its canonical high part has zero, one, or two copies
of B, and its lower bits are squarefree. The neighboring high-block
enumerator counts all internal binary carry boundaries by trailing-one
length and remaining weight, includes transitions between the B-copy
layers, and includes the two external boundaries. Allowance `-1` correctly
denotes an empty block.

When the window is at least the bin width, the local coverage increments
are differences between nested binary weight balls. Their sign is fixed
by the two high-block allowances. Consequently a closed bin's endpoint
maximum is a valid upper weight for its actual integer center positions.
The script computes exact first and second moments of those upper weights;
it need not assert they equal the actual half-open-bin maxima. Switching
from exclusive to inclusive prefixes changes their sums by the full
increment and their squared sums by its square, by telescoping.

When the window is narrower than a bin, its lower window-size digits run
through distinct bit patterns, and every pattern fits the larger of the
two block allowances. The resulting binomial-ball bound is an upper bound,
not an equality claim.

## From moments to the cover obstruction

Let `b_i` be these upper bin weights, `t_i` the numbers of actual centers,
and `K` the upper bound on all within-bin unordered center pairs. Since
`t <= 1+sqrt(t(t-1))`, Cauchy--Schwarz gives

    sum b_i t_i <= B1 + sqrt(2 K B2).

Here `K <= 2 * missing`, from multiplicity at most two for each allowed
positive difference. Therefore the integer cover size is at most
`B1 + floor(sqrt(4 * missing * B2))`. A strict deficit proves the gate
without assuming an optimal price, numerical LP accuracy, or a bound on
the number of frontiers. The algorithm may become expensive at larger
heights; polynomial complexity is not asserted.

The publication-audit worker separately checked 494 sign-budget profiles,
565 wide-window moment pairs, 405 narrow-window domination cases, and all
28 frozen height-six rows by different methods. No concrete mathematical
gap was found. Higher-height gates must still be individually verified or
covered by a proved general bound.
