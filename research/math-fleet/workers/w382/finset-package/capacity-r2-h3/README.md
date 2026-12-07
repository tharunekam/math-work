# Opposite-half capacity for the 2,892 physical masks

The target is H2 of the proposed 23-point catalogue reduction. Fixing any listed mask on sites 0 through 44, at most 17 sites from 45 through 89 can belong to a four-term-progression-free selection.

Each selected site marks forbidden fourth terms when the first three terms of a progression are present. The search tests both choices at each remaining site. Two partitions of the suffix into twelve-site intervals bound the number of additional selections. Each interval uses the exact maximum for its currently available sites. The proof checks the upper bound for every one of the 4,096 possible interval masks by enumerating allowed subselections. Padding beyond the physical board contributes zero.

Run `node verify.mjs` from this directory to replay the same Boolean decisions independently. The replay checks 436,269 tile states and 518,076 states across the 2,892 fixed masks. The largest single search visits 4,513 states. The 121 proof blocks contain the parent catalogue in its original order.

The Lean source is a candidate proof until the original checker returns its verdict. The run stages the two required local reduction files, uses the pinned upstream checker and catalogue, and records its diagnostics separately.
