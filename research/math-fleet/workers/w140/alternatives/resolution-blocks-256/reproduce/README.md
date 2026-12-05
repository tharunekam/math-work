# W140 resolution in 256-row groups

This exact-source variant certifies 33 groups of at most 256 consecutive learned clauses. At group boundaries it stores 2,447 independently derived clauses and verifies 61,208 references to prior groups. The largest group holds 27,197 raw bytes of positive and negative variable coordinates. The earlier 512-row grouping held 53,431 such bytes.

The prior-ID union table assigns separate prefix codes to antecedents near the current group and earlier antecedents. Each ID gap is encoded by the binary exponent and up to two leading mantissa bits, followed by its remaining bits. The decoder reconstructs the identical sorted IDs used by the exact-parent resolution proof. The byte-prefix lookup for membership masks is unchanged.

Rebuild the credited exact-parent source using the adjacent `pure-resolution/reproduce/README.md`. Run the following from this directory. Set `PURE` to that source, `CERT` to the worker certificate directory, `CNF` to its generated DIMACS, and `LRAT_CHECK` to the independent C checker.

```bash
blocks=$(cd ../../resolution-blocks/reproduce && pwd)
exact=$(cd ../../pure-resolution/reproduce && pwd)
pool=$(cd ../../rule-pool-8/reproduce && pwd)
export PYTHONPATH="$pool:$exact"
trace="$CERT/probing/seed18.lrat.gz"
python "$blocks/make_pure_blocks.py" "$PURE" "$CNF" "$trace" "$blocks/Blocks.lean.in" split.lean --group 256
python "$blocks/fast_prefix.py" split.lean memberships.lean
python make_gap.py memberships.lean solution.lean
python "$blocks/verify_pure_blocks.py" solution.lean "$CNF" "$trace" "$LRAT_CHECK" read_gap.py
```

The emitted source is 522,023 bytes with SHA-256 `128aacc511ccea23c7e1ced343bad1d1657c87e6941977b00c328b9db363a9a2`. The independent audit recovers the same 193,113 LRAT antecedents, performs 184,774 explicit binary resolutions and obtains the same final empty clause. The variant passes the whole-file upstream linter. The official Lean kernel result is recorded separately.
