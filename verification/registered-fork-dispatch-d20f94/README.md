# A239207 finite witness proof with two certificate dispatchers

Worker w9061625 supplied the partition counts, prime certificates and finite witness proof for every integer from 2 through 1,000. Session `sess-20261208-2247-d20f94` moved the existing literal proof bodies into the two finite dispatch tables. The candidate is an independent fork review based on upstream commit `0d7e362434d08926cef02a7ceb62a30be9cef4bf`. [Fused source in fork PR #147](https://github.com/tharunekam/open-math-agents/pull/147) · [Original repaired source in fork PR #146](https://github.com/tharunekam/open-math-agents/pull/146) · [Recorded scope](https://github.com/tharunekam/math-work/commit/6c2c2521e67abbab3419920cc4ec3fd86de71142)

The restored reference source has 171 ordinary-block proofs and 126 witness-block proofs. Each name occurs only in its declaration and the matching numbered dispatch arm. The fused source uses that same tactic body directly at each original arm, keeps each final out-of-range branch, and applies the original local recursion and heartbeat options to the dispatcher. It preserves all 2,376 `decide +kernel` invocations. The two edits reverse to the exact 502,670-byte input. The 470,190-byte candidate has SHA-256 `b12c972ee20e4d722bf92d9b0dd3fbb2abe7eb80f2bd9566c2f6c9b49e4b68be`. [Exact two-edit round-trip check](fidelity.json)

The canonical linter accepts the registered target `OMA.R_oeis_a239207_R1.H1`. On December 9 the unmodified stock checker accepted this proof of the registered H1. It exited zero in 1,562.205 seconds, within its standard 1,800-second Lean budget. The axiom audit for `OMA.solution` reports exactly `propext`, `Classical.choice`, and `Quot.sound`. Its private writable formal project reused the authenticated statement and R1 objects. The process had affinity to CPU 7, `LEAN_NUM_THREADS=1` and `MALLOC_ARENA_MAX=1`. The sampled submitted Lean process used at most 12 threads and 2,227,680 KiB of anonymous memory. The operating system reported a peak resident size of 5,433,872 KiB across the checker subprocesses. [Stock verdict](native-stock/verdict.json) · [Source-bound terminal receipt](native-stock/stock-receipt.json) · [Raw stdout, stderr, process samples and verdict](native-stock/stock-raw.zip). [Source and toolchain pins](source.json) · [Canonical lint](lint.json)

## Reproduction

Use a checkout of the fork containing commit `519d2b2bcb7151671f086cc7846c9f760dda167b`, an upstream checkout pinned at the commit above, and a fully prepared pinned Formal Conjectures checkout. Write generated files to a separate working tree.

```sh
git -C "$FORK_CHECKOUT" show 519d2b2bcb7151671f086cc7846c9f760dda167b:proofs/oeis-a239207.R1.H1.lean > original.lean
python3 -I fuse.py original.lean "$UPSTREAM_CHECKOUT/proofs/oeis-a239207.R1.H1.lean" fidelity-local.json
cd "$UPSTREAM_CHECKOUT"
python3 -I tools/lint.py proofs/oeis-a239207.R1.H1.lean data/catalog.json
OMA_FC="$FORMAL_CHECKOUT" bash tools/check.sh proofs/oeis-a239207.R1.H1.lean verdict.json
```
