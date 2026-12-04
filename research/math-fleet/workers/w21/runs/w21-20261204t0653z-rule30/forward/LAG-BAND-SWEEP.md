# Simultaneous differences in a band measured from the later left edge

Fix a positive integer lag `p`. At age `t` and depth `k ≥ 0`, compare the
two singleton rows at the common physical site `k−t−p`, at ages `t` and
`t+p`. Denote their inequality by `δ_t(k)`. There is a permanent
disagreement at depth zero. The later row is black at its left edge and
the earlier row is strictly west of its left edge there.

For `m ≥ 1` let `r` be the greatest depth at most `2m` with `δ_t(r)`.
If `r ≤ 2m−2`, the greatest mismatch at the next time in this prefix is
exactly `r+2`. The two updates at depth `r+2` have different left inputs
at depth `r` and matching middle and right inputs at depths `r+1,r+2`.
Rule 30 is permutive in this left input. At each greater depth through
`2m`, all three inputs agree. Consequently every `m+1` consecutive ages
contain a disagreement in the pair of depths `{2m−1,2m}`.

Equivalently, suppose both depths of a pair agree on an interval of
ages. At two consecutive ages with this agreement the update at the
greater depth recovers equality two depths west at the earlier age.
The update at the smaller depth then recovers equality one further
depth west. This gives the pair two depths west on the interval with
its final age removed. Repetition would take `m+1` quiet ages of the
outer pair to two quiet ages of `{1,2}`, forcing depth zero to agree.

For any integer `J ≥ 1` set `T=2^J`. In every `T` consecutive ages,
group the disjoint pairs by `2^(q−1) ≤ m < 2^q` for `1 ≤ q ≤ J`.
Each pair has a hit in each `2^q`-age subinterval of a partition. The
level contains `2^(q−1)` pairs and contributes at least `T/2` site-age
disagreements. Depth zero contributes another `T`. Therefore some age
of this interval has at least `ceil(1+J/2)` simultaneous mismatches on
`0 ≤ k ≤ 2T−2`. For `M ≥ 2`, `T=4^(M−1)` guarantees at least `M`.
Starting ages `s` with `s+p > 2T−2` put the complete band strictly west
of the origin at every age covered. The band moves with the left edge.

The same argument applies to another binary radius-one rule with the
same west edge and left permutivity, including Rule 90. A fixed central
site requires additional information on the orbit. The argument uses
the standard permutive front transport and the actual singleton edge.
