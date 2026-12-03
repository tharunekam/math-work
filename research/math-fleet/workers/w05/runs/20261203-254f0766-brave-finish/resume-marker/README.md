# A rank-step theorem for changed large-coin multiplicities

`MarkerRay.lean` extends the byte-identical checked `RankStep.lean` with
`OMA.CoinPredecessor489584.rank_step_ray_of_large_count_change`.

It replaces omission of the step coin by a change in the multiplicity of
some coin strictly larger than `2^q Q`. The only possible obstruction to
the old ray proof is an ordinary binary carry, and that preserves every
such multiplicity. A changed large-coin count therefore yields the whole
bounded-rank ray, in either direction of the count change.

The full source passed Lean 4.33.1 in GitHub Actions run 47141322575, exiting
0 on 2026-12-03 at 15:42:09 UTC, with only propext, Classical.choice and
Quot.sound. Source SHA-256:
`5a9c64b3fdc815f281c9946fea2e6191f251797228ebec34a2fd1e906925d375`.
Its exact compiler log and receipt are saved beside the source as
`hosted-kernel.log` and `hosted-verification.json`.

The original MO 489584 root is still unresolved; the receipt verifies this
auxiliary theorem and does not assert official root acceptance or a merge.
