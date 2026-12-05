# Sparse checkpoints for the triangle Ramsey upper bound

For a nondecreasing sequence of nonnegative integers `f`, define its normalized value at `n` as `f(n) log(n) / n²`. If `1 ≤ a ≤ n ≤ b`, the normalized value at `n` is at most the normalized value at `b` times `(b/a)²`. This follows from monotonicity of both `f` and the logarithm and the lower bound on the squared denominator.

For a strictly increasing sequence of positive integer checkpoints whose successive ratio tends to one, this factor tends to one. Theorem `upper_of_mesh` transfers every eventual upper coefficient on the checkpoints to the full sequence with arbitrarily small error. The conclusion also applies to checkpoints with an initial zero, since the proof only uses sufficiently large indices.

Theorem `half_upper_of_checkpoints` specializes this result to the classical Ramsey number `R(3,n)` and the proposed upper coefficient `1/2`. Theorem `half_upper_of_power_checkpoints` allows an arbitrary fixed positive integer degree `p`. For example, the upper estimate at all sufficiently large squares would imply it at every sufficiently large integer. Establishing the sharp estimate on the checkpoints remains open.

The Ramsey-number definition and binomial finite Ramsey theorem come from Formal Conjectures commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. The nonemptiness proof for the defining minimum adapts the finite witness argument credited to @gdyan2022 in the merged lower-bound proof, Git blob `9d7346f59090b01d097ff6d4783bd6e624eff5f9`. The module imports the definitions and proves the required monotonicity directly.
