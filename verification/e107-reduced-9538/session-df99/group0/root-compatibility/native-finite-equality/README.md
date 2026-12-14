# Exact finite atom-table equality check

Session: `sess-20261214-0410-df99`.

**Result: `FINITE_EXTRACTION_KERNEL_VERIFIED`.** The genuine Lean 4.33.1 compiler
(commit `819816b2e0a3bf405af45ae5c7af2491d8f5bee6`) compiled the extracted module
with exit code 0 in 13.88 seconds. Its independent `leanchecker` replay finished
with exit code 0 in 1.93 seconds. Both stderr logs are empty.

## Source binding

The original is the exact `tharunekam/math-work` blob
`23633eec61ddbefaf8a9f7bc52de4dd4a019bf32` at
`e9385ad69b934122ba3a13d4e53b5faefb493192:lemmas/E107Session82f0/Prototype/Root.lean`.
Its SHA-256 is
`e75848b7f627a9191da6bddb32df06ed577527ff3f27bee609d4b94183befb08`.

The peer candidate is the exact blob
`6fb29295a576e9150d58b399930e0c6f0d6d208c` at
`ae6d33ac2615c421cf86405e6ba7f2945247c779:lemmas/E107Session8f15/Root.lean`.
Its SHA-256 is
`e1ad997a5e1c281e0af7dec198350da35de60b5804e46e5f74320f94f5e0a1f2`.

Both ordered 1,926-atom payloads have SHA-256
`18b1d2758dac897f46355e2e1fc00af61385d27a31ca12ed7079e36ac2f761e1`.
The payload files preserve each literal's source text, one literal per line.

## Proven statements

The shared `Point := Fin 16`, `Atom`, indexing functions, `Segment`, `leaf`,
`join`, complete `entries` array, and array/lookup bridge declarations are
copied verbatim and verified byte-identical between both inputs. Both complete
table declaration blocks are copied verbatim under separate namespaces using
those shared types. No placeholder declarations are introduced.

Six closed theorems are proved by `rfl`: equality of the entire segments,
their entire lookup functions, `fastTab`, and entry arrays; the compacted count
being 1926; and equality between the original array's list and the compacted
segment values. Both original source `tabRead_eq_fastTab` theorems also compile.
All eight `#print axioms` reports contain only standard `propext`.

## Exact check commands

Run from this directory with the pinned runtime on `PATH`:

```sh
lean --root=. -j1 -M2048 -DElab.async=false -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false --json -o TableEquality.olean TableEquality.lean
LEAN_PATH=. leanchecker -v TableEquality
```

`receipt.json` records the exact commands, exits, timing, axiom reports and
output hashes. `compile.stdout`, `compile.stderr`, `kernel.stdout`, and
`kernel.stderr` are the raw output. `extraction-manifest.json` records the exact
source and extraction hashes; `provenance.json` additionally binds immutable
Git commits/blobs and both literal payloads. `extract_compare.py` and
`run_check.py` reproduce the extraction and check.

## Scope

This verifies the exact finite-table refactor under genuine Lean definitions.
Canonical Root import closure, the full geometric theorem, and official stock
checker acceptance remain separate gates. Every receipt marks those three
claims false. No shared source, claim, or remote repository was modified by
this diagnostic. Earlier `Prelude` files are dependency-probing artifacts;
the authoritative completed comparison is `TableEquality` and `receipt.json`.
