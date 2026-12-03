# A rank-step theorem for changed large-coin multiplicities

`MarkerRay.lean` extends the byte-identical checked `RankStep.lean` with
`OMA.CoinPredecessor489584.rank_step_ray_of_large_count_change`.

It replaces omission of the step coin by a change in the multiplicity of
some coin strictly larger than `2^q Q`. The only possible obstruction to
the old ray proof is an ordinary binary carry, and that preserves every
such multiplicity. A changed large-coin count therefore yields the whole
bounded-rank ray, in either direction of the count change.

This suffix is a candidate until its own exact kernel receipt succeeds.
The original MO 489584 root is still unresolved.
