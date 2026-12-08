# 263-row transfer to the canonical unitary-perfect predicate

Use the existing cross-seed workflow's pinned Formal Conjectures project, genuine
catalogue checkout and initialized OMA Lake libraries. The replay freshly stages
the canonical reduction and builds it with Lake, rebuilds the finite route
certificate, recompiles the three authentic W154 sources, and finally typechecks
and independently replays each of the new adapter modules.

```sh
python3 replay.py \
  --evidence /absolute/path/to/math-work \
  --formal /absolute/path/to/formal-conjectures \
  --canonical /absolute/path/to/open-math-agents \
  --prime-replay /absolute/path/to/finite-route-primality/replay.py \
  --stage /absolute/path/to/new-stage \
  --receipt /absolute/path/to/result.json
```

The finite route primality runner takes two positional arguments (the fleet
checkout and build stage) and generates `Extended53RoutePrimeDomain.olean`.
The final audit checks both the ordered-seed theorem and its cofactor projection.
The runner accepts only the three canonical axioms. The explicit `--transfer`
option selects a checkout location for the generic `Level18W154Transfer.lean`
when it lives outside the standard `lemmas` directory.

The source hashes of `Repeated53Levels.lean`, `UnitaryOrdinaryPaths.lean` and
`Unitary53OddPaths.lean` match those used by hosted job 147215845019, which built
the genuine upstream reduction first. That historical run covers an earlier
23-case application. The independent 263-case application requires its own final
compiler and kernel receipt.
